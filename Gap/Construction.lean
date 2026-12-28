module

public import Gap.Diagonal
public import Gap.Law
public import Gap.Reader

/-!
# Marked blocks on a common image

A list of neutral words is built from all the single edits with both
tags. A return word made of neutral words is invisible to the reader.
On the forward side, the edit matching a pair can depend on that pair.
This suffices to prove injectivity on the return image.
-/

@[expose] public section

namespace Gap

variable {N k : ℕ}

def neutral (w : List (Query k)) :=
  (edits w).flatMap (fun v => [tag false :: v, tag true :: v])

theorem neutral_length (w : List (Query k)) : (neutral w).length = 2 * w.length := by
  unfold neutral
  generalize hx : edits w = xs
  have h := edits_length w
  rw [hx] at h
  rw [← h]
  clear hx h
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [ih, Nat.mul_succ]

theorem mem_neutral {z : List Symbol} {w : List (Query k)} :
    z ∈ neutral w ↔ ∃ b : Bool, ∃ v ∈ edits w, z = tag b :: v := by
  simp only [neutral,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨v,hv,h|h⟩
    · exact ⟨false,v,hv,h⟩
    · exact ⟨true,v,hv,h⟩
  · rintro ⟨⟨⟩,v,hv,rfl⟩
    · exact ⟨v,hv,Or.inl rfl⟩
    · exact ⟨v,hv,Or.inr rfl⟩

def image (D : Table Symbol (Fin N)) (W : List Symbol) := Set.range (run D W)

def Returns (N : ℕ) (pool : List (List Symbol)) (W : List Symbol) : Prop :=
  ∀ D : Table Symbol (Fin N), ∀ u ∈ pool, Set.InjOn (run D (u ++ W)) (image D W)

/-- The finite return bound needed from the common-return construction.
The count B is measured in members of the list, before flattening. -/
def ReturnBound (N M B : ℕ) : Prop :=
  ∀ pool : List (List Symbol), pool.length ≤ M →
    ∃ chunks : List (List Symbol), chunks.length ≤ B ∧
      (∀ w ∈ chunks, w ∈ pool) ∧ Returns N pool chunks.flatten

def block (w : List (Query k)) (W : List Symbol) (b : Bool) :=
  (tag b :: original w) ++ W

theorem marked_inj (w : List (Query k)) (W : List Symbol)
    (served : ∀ r : Request N, Served w r) (ret : Returns N (neutral w) W)
    (D : Table Symbol (Fin N)) (b : Bool) :
    Set.InjOn (run D (block w W b)) (image D W) := by
  intro p hp q hq e
  obtain ⟨v,hv,ep,eq⟩ := served (D,D (tag b) p,D (tag b) q)
  change run D (original w) (D (tag b) p) = run D v (D (tag b) p) at ep
  change run D (original w) (D (tag b) q) = run D v (D (tag b) q) at eq
  apply ret D _ (mem_neutral.mpr ⟨b,v,hv,rfl⟩) hp hq
  simp only [block,run_append,run_cons,ep,eq] at e ⊢
  exact e

def marked (w : List (Query k)) (W : List Symbol) (u : List Bool) :=
  W ++ u.flatMap (block w W)

theorem run_subst {α β Q : Type} (D : Table β Q) (f : α → List β) (u : List α) (q : Q) :
    run D (u.flatMap f) q = run (fun b => run D (f b)) u q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => rw [List.flatMap_cons,run_append,ih,run_cons]

theorem forward (w : List (Query k)) (W : List Symbol)
    (served : ∀ r : Request N, Served w r) (ret : Returns N (neutral w) W)
    {u v : List Bool} (law : Law N u v) (D : Table Symbol (Fin N)) (q : Fin N) :
    run D (marked w W u) q = run D (marked w W v) q := by
  rw [marked,marked,run_append,run_append,run_subst,run_subst]
  apply law_on_image law (image D W) _ _ (marked_inj w W served ret D) ⟨q,rfl⟩
  intro b p _
  exact ⟨_,(run_append D (tag b :: original w) W p).symm⟩

theorem neutral_back (w : List (Query k)) (xs : List (List Symbol))
    (h : ∀ v ∈ xs, v ∈ neutral w) : backwards k xs.flatten ready = ready := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    obtain ⟨b,t,ht,rfl⟩ := mem_neutral.mp (h v (by simp))
    rw [List.flatten_cons,back_append,ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)),
        back_cons,edit_fails ht]
    rfl

theorem marked_back (w : List (Query k)) (W : List Symbol)
    (h : backwards k W ready = ready) (u : List Bool) (b : Bool) :
    backwards k (marked w W (u ++ [b])) ready = done b := by
  simp only [marked, List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    back_append,block,back_cons,h,original_ready]
  change backwards k W (backwards k _ (done b)) = _
  simp

theorem neutral_size (w : List (Query k)) (xs : List (List Symbol))
    (h : ∀ v ∈ xs, v ∈ neutral w) :
    xs.flatten.length = xs.length * ((original w).length + 1) := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨b,t,ht,rfl⟩ := mem_neutral.mp (h v (by simp))
    rw [List.flatten_cons, List.length_append, List.length_cons, edit_length ht,
      ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)),List.length_cons,Nat.succ_mul]
    omega

theorem marked_length (w : List (Query k)) (W : List Symbol) (u : List Bool) :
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

end Gap
