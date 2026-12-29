module

public import Gap.Probe
public import Gap.Generator

/-!
# Silent edits and marked blocks

In reverse, the query selects a slot, the address redirects it, and the
mask returns the answer. Failure persists through earlier tests up to the
tag, which clears it. A tag reached without failure locks in a bit.
-/

@[expose] public section
namespace Gap.Near

variable {N k t r : ℕ} {Z : Rows k t r}

def slot (i : Fin k) : Reader k := .inl i.succ

def step (Z : Rows k t r) : Table (Letter k t r) (Reader k)
  | _, .inr (some b) => done b
  | .inl _, .inr none => ready
  | .inr _, .inr none => failed
  | .inl b, .inl _ => done b
  | .inr (.inl s), .inl j =>
      Fin.cases ready (fun i ↦ if i ∈ s then ready else failed) j
  | .inr (.inr (.inl a)), .inl j =>
      Fin.cases ready (fun i ↦ slot (lookup Z a i)) j
  | .inr (.inr (.inr i)), .inl _ => slot i

def read (Z : Rows k t r) (v : List (Letter k t r)) (q : Reader k) :=
  v.foldr (step Z) q

theorem read_append (v w : List (Letter k t r)) (q : Reader k) :
    read Z (v ++ w) q = read Z v (read Z w q) := List.foldr_append

theorem read_cons (a : Letter k t r) (w : List (Letter k t r)) (q : Reader k) :
    read Z (a :: w) q = step Z a (read Z w q) := rfl

@[simp] theorem locked (w : List (Letter k t r)) (b : Bool) :
    read Z w (done b) = done b := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [read_cons,ih]; rfl

theorem checked (x : Entry k t r) (i : Fin k) :
    read Z (probe x i) ready = if i ∈ answer Z x then ready else failed := by
  simp [read,step,probe,mask,index,ask,ready,slot,answer]

@[simp] theorem probe_failed (x : Entry k t r) (i : Fin k) :
    read Z (probe x i) failed = failed := rfl

@[simp] theorem original_ready (w : List (Test Z)) : read Z (original w) ready = ready := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [original_cons,read_append,ih,good,checked,a.property.1]

theorem edit_fails {w : List (Test Z)} {v : List (Letter k t r)} (h : v ∈ edits w) :
    read Z v ready = failed := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons a w ih =>
    simp only [edits,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨b,hb,rfl⟩
    · simp [read_append,bad,checked,a.property.2]
    · simp [read_append,ih hb,good]

def pool (w : List (Test Z)) :=
  (edits w).flatMap (fun v ↦ [mark false :: v, mark true :: v])

theorem pool_length (w : List (Test Z)) : (pool w).length = 2 * w.length := by
  unfold pool
  generalize hx : edits w = xs
  have h := edits_length w
  rw [hx] at h
  rw [← h]
  clear hx h
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [ih,Nat.mul_succ]

theorem mem_pool {z : List (Letter k t r)} {w : List (Test Z)} :
    z ∈ pool w ↔ ∃ b : Bool, ∃ v ∈ edits w, z = mark b :: v := by
  simp only [pool,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨v,hv,h|h⟩
    · exact ⟨false,v,hv,h⟩
    · exact ⟨true,v,hv,h⟩
  · rintro ⟨⟨⟩,v,hv,rfl⟩
    · exact ⟨v,hv,Or.inl rfl⟩
    · exact ⟨v,hv,Or.inr rfl⟩

/-- All return words are measured in chunks, before flattening. -/
def Returns (N : ℕ) (xs : List (List (Letter k t r))) (W : List (Letter k t r)) : Prop :=
  ∀ D : Table (Letter k t r) (Fin N), ∀ u ∈ xs,
    Set.InjOn (run D (u ++ W)) (Set.range (run D W))

def ReturnBound (N k t r M B : ℕ) : Prop :=
  ∀ xs : List (List (Letter k t r)), xs.length ≤ M →
    ∃ chunks : List (List (Letter k t r)), chunks.length ≤ B ∧
      (∀ w ∈ chunks, w ∈ xs) ∧ Returns N xs chunks.flatten

def block (w : List (Test Z)) (W : List (Letter k t r)) (b : Bool) :=
  (mark b :: original w) ++ W

def marked (w : List (Test Z)) (W : List (Letter k t r)) (u : List Bool) :=
  W ++ u.flatMap (block w W)

theorem injective_block (w : List (Test Z)) (W : List (Letter k t r))
    (served : ∀ q : Request N k t r, Served w q) (ret : Returns N (pool w) W)
    (D : Table (Letter k t r) (Fin N)) (b : Bool) :
    Set.InjOn (run D (block w W b)) (Set.range (run D W)) := by
  intro p hp q hq e
  obtain ⟨v,hv,ep,eq⟩ := served (D,D (mark b) p,D (mark b) q)
  change run D (original w) (D (mark b) p) = run D v (D (mark b) p) at ep
  change run D (original w) (D (mark b) q) = run D v (D (mark b) q) at eq
  apply ret D _ (mem_pool.mpr ⟨b,v,hv,rfl⟩) hp hq
  simp only [block,run_append,run_cons,ep,eq] at e ⊢
  exact e

theorem forward (w : List (Test Z)) (W : List (Letter k t r))
    (served : ∀ q : Request N k t r, Served w q) (ret : Returns N (pool w) W)
    {u v : List Bool} (law : Law N u v) (D : Table (Letter k t r) (Fin N)) (q : Fin N) :
    run D (marked w W u) q = run D (marked w W v) q := by
  rw [marked,marked,run_append,run_append,run_subst,run_subst]
  apply law_on_image law (Set.range (run D W)) _ _ (injective_block w W served ret D) ⟨q,rfl⟩
  intro b p _
  exact ⟨_,(run_append D (mark b :: original w) W p).symm⟩

theorem silent (w : List (Test Z)) (xs : List (List (Letter k t r)))
    (h : ∀ v ∈ xs, v ∈ pool w) : read Z xs.flatten ready = ready := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨b,t,ht,rfl⟩ := mem_pool.mp (h v (by simp))
    rw [List.flatten_cons,read_append,ih (fun z hz ↦ h _ (List.mem_cons_of_mem _ hz)),
        read_cons,edit_fails ht]
    rfl

theorem marked_back (w : List (Test Z)) (W : List (Letter k t r))
    (h : read Z W ready = ready) (u : List Bool) (b : Bool) :
    read Z (marked w W (u ++ [b])) ready = done b := by
  simp only [marked,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    read_append,block,read_cons,h,original_ready]
  change read Z W (read Z _ (done b)) = _
  simp

theorem pool_size (w : List (Test Z)) (xs : List (List (Letter k t r)))
    (h : ∀ v ∈ xs, v ∈ pool w) :
    xs.flatten.length = xs.length * ((original w).length + 1) := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨b,t,ht,rfl⟩ := mem_pool.mp (h v (by simp))
    rw [List.flatten_cons,List.length_append,List.length_cons,edit_length ht,
      ih (fun z hz ↦ h _ (List.mem_cons_of_mem _ hz)),List.length_cons,Nat.succ_mul]
    omega

theorem marked_length (w : List (Test Z)) (W : List (Letter k t r)) (u : List Bool) :
    (marked w W u).length =
      W.length + u.length * ((original w).length + 1 + W.length) := by
  unfold marked
  rw [List.length_append]
  congr 1
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.flatMap_cons,List.length_append,ih,block,List.length_append,
      List.length_cons,List.length_cons,Nat.succ_mul]
    omega

end Gap.Near
