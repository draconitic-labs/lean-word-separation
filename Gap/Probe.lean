module

public import Gap.Reindex
public import Gap.Binary

/-!
# Three-letter probes

An entry is a subset followed by an address. The third letter queries one
bit of the reindexed subset. For each test, two entries give opposite
answers to the same query. One list of such tests serves every ordered
pair of states of every forward table.
-/

@[expose] public section
namespace Gap.Near

abbrev Letter (k t r : ℕ) := Bool ⊕ (Bits k ⊕ (Address k t r ⊕ Fin k))
abbrev Test {k t r : ℕ} (Z : Rows k t r) :=
  {v : (Entry k t r × Entry k t r) × Fin k //
    v.2 ∈ answer Z v.1.1 ∧ v.2 ∉ answer Z v.1.2}

variable {N k t r : ℕ} {Z : Rows k t r}

def mark (b : Bool) : Letter k t r := .inl b
def mask (s : Bits k) : Letter k t r := .inr (.inl s)
def index (a : Address k t r) : Letter k t r := .inr (.inr (.inl a))
def ask (i : Fin k) : Letter k t r := .inr (.inr (.inr i))

def probe (x : Entry k t r) (i : Fin k) : List (Letter k t r) :=
  [mask x.1,index x.2,ask i]

def good (a : Test Z) := probe a.val.1.1 a.val.2
def bad (a : Test Z) := probe a.val.1.2 a.val.2

def original (w : List (Test Z)) := w.flatMap good

def edits : List (Test Z) → List (List (Letter k t r))
  | [] => []
  | a :: w => (bad a ++ original w) :: (edits w).map (fun v ↦ good a ++ v)

@[simp] theorem original_nil : original ([] : List (Test Z)) = [] := rfl

theorem original_cons (a : Test Z) (w : List (Test Z)) :
    original (a :: w) = good a ++ original w := rfl

theorem original_append (v w : List (Test Z)) :
    original (v ++ w) = original v ++ original w := by simp [original]

theorem original_length (w : List (Test Z)) :
    (original w).length = w.length * 3 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [original_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

@[simp] theorem edits_length (w : List (Test Z)) : (edits w).length = w.length := by
  induction w <;> simp_all [edits]

theorem edit_length {w : List (Test Z)} {v : List (Letter k t r)} (h : v ∈ edits w) :
    v.length = (original w).length := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons a w ih =>
    simp only [edits,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨b,hb,rfl⟩
    · simp [original_cons,good,bad,probe]
    · simp [original_cons,ih hb]

theorem edit_old {w : List (Test Z)} {v : List (Letter k t r)}
    (a : Test Z) (h : v ∈ edits w) : v ++ good a ∈ edits (w ++ [a]) := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons b w ih =>
    simp only [edits,List.mem_cons,List.mem_map] at h
    rw [List.cons_append,edits,List.mem_cons]
    rcases h with rfl | ⟨c,hc,rfl⟩
    · left
      simp [original_append,original_cons]
    · right
      exact List.mem_map.mpr ⟨_,ih hc,(List.append_assoc ..).symm⟩

theorem edit_last (w : List (Test Z)) (a : Test Z) :
    original w ++ bad a ∈ edits (w ++ [a]) := by
  induction w with
  | nil => simp [edits]
  | cons b w ih =>
    rw [List.cons_append,edits,original_cons,List.append_assoc]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

open scoped Classical
abbrev Request (N k t r : ℕ) := Table (Letter k t r) (Fin N) × Fin N × Fin N

def entryCount (k t r : ℕ) := 2^k * (k^(2^t) * r)
def rounds (N k t r : ℕ) := N * (N * Fintype.card (Letter k t r) + 2)
def size (N k t r : ℕ) := rounds N k t r * (entryCount k t r * entryCount k t r * k)

theorem alphabet_count (k t r : ℕ) :
    Fintype.card (Letter k t r) = 2 + (2^k + (k^(2^t)*r + k)) := by
  simp [Letter,Address,Bits]

theorem test_count (Z : Rows k t r) :
    Fintype.card (Test Z) ≤ entryCount k t r * entryCount k t r * k := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp [Entry,entryCount,Address,Bits]

theorem request_count (N k t r : ℕ) :
    Fintype.card (Request N k t r) < 2^rounds N k t r := by
  have hn : N < 2^N := Nat.lt_two_pow_self
  have hp := Nat.pow_lt_pow_left hn
    (show N * Fintype.card (Letter k t r) + 2 ≠ 0 by omega)
  rw [rounds,pow_mul]
  convert hp using 1
  simp only [Request, Table, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    pow_add,pow_mul,sq]

def Served (w : List (Test Z)) (q : Request N k t r) : Prop :=
  ∃ v ∈ edits w,
    run q.1 (original w) q.2.1 = run q.1 v q.2.1 ∧
    run q.1 (original w) q.2.2 = run q.1 v q.2.2

theorem keep (w : List (Test Z)) (a : Test Z) (q : Request N k t r)
    (h : Served w q) : Served (w ++ [a]) q := by
  obtain ⟨v,hv,hp,hq⟩ := h
  refine ⟨_,edit_old a hv,?_⟩
  simp only [original_append,original_cons,original_nil,List.append_nil,
    run_append,hp,hq,and_self]

theorem meet (hz : Escapes N Z) (hs : N * volume k t < 2^k)
    (w : List (Test Z)) (q : Request N k t r) :
    ∃ a, Served (w ++ [a]) q := by
  let f (i : Fin N) (s : Bits k) := q.1 (mask s) (run q.1 (original w) i)
  let g (a : Address k t r) := q.1 (index a)
  obtain ⟨x,y,hp,hq,ne⟩ := collide Z hz hs (f q.2.1) (f q.2.2) g g
  have go (u v : Entry k t r) (i : Fin k)
      (hu : i ∈ answer Z u) (hv : i ∉ answer Z v)
      (h₁ : g u.2 (f q.2.1 u.1) = g v.2 (f q.2.1 v.1))
      (h₂ : g u.2 (f q.2.2 u.1) = g v.2 (f q.2.2 v.1)) :
      ∃ a, Served (w ++ [a]) q := by
    let a : Test Z := ⟨((u,v),i),hu,hv⟩
    refine ⟨a,_,edit_last w a,?_⟩
    unfold g f at h₁ h₂
    simp only [original_append,original_cons,original_nil,List.append_nil,
      good,bad,probe,run_append,a,run_cons,run_nil,h₁,h₂,and_self]
  by_cases h : answer Z x ⊆ answer Z y
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp (fun h' ↦ ne (Finset.Subset.antisymm h h'))
    exact go y x i hi hj hp.symm hq.symm
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
    exact go x y i hi hj hp hq

theorem simultaneous (hN : 0 < N) (hz : Escapes N Z) (hs : N * volume k t < 2^k) :
    ∃ w : List (Test Z), w.length ≤ size N k t r ∧ ∀ q : Request N k t r, Served w q := by
  let p : Fin N := ⟨0,hN⟩
  obtain ⟨a,_⟩ := meet hz hs [] (fun _ x ↦ x,p,p)
  let _inst : Nonempty (Test Z) := ⟨a⟩
  obtain ⟨w,hw,h⟩ := shortCover Served keep (meet hz hs) _ (request_count N k t r)
  exact ⟨w,hw.le.trans (Nat.mul_le_mul_left _ (test_count Z)),h⟩

end Gap.Near
