module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TakeDrop

/-!
# Packets and single-packet substitutions

The payload is k bits. Appending i zeros makes position i (zero-based from
the left) the kth bit from the right. A query provides one payload answering
yes and one answering no to the same test. Both encodings have equal length.
-/
@[expose] public section

namespace Gap

abbrev Table (α Q : Type) := α → Q → Q
abbrev Symbol := Option (Bool ⊕ Bool)
def tag (b : Bool) : Symbol := some (.inl b)
def digit (b : Bool) : Symbol := some (.inr b)
def stop : Symbol := none

variable {α Q : Type}
def run (D : Table α Q) (w : List α) (q : Q) : Q := w.foldl (fun x a => D a x) q

@[simp] theorem run_nil (D : Table α Q) (q : Q) : run D [] q = q := rfl
@[simp] theorem run_cons (D : Table α Q) (q : Q) (a : α) (w : List α) :
    run D (a :: w) q = run D w (D a q) := rfl
theorem run_append (D : Table α Q) (v w : List α) (q : Q) :
    run D (v ++ w) q = run D w (run D v q) := List.foldl_append

variable {k : ℕ}
abbrev Payload (k : ℕ) := Fin k → Bool
def data (s : Payload k) := (List.ofFn s).map digit
def packet (s : Payload k) (i : Fin k) :=
  data s ++ (List.replicate i.val (digit false) ++ [stop])

theorem packet_length (s : Payload k) (i : Fin k) :
    (packet s i).length = k + i.val + 1 := by
  simp [packet, data, Nat.add_assoc]

abbrev Query (k : ℕ) :=
  {x : (Payload k × Payload k) × Fin k // x.1.1 x.2 = true ∧ x.1.2 x.2 = false}

def yes (a : Query k) := packet a.val.1.1 a.val.2
def no (a : Query k) := packet a.val.1.2 a.val.2

theorem query_count (k : ℕ) :
    Fintype.card (Query k) ≤ (2^k * 2^k) * k := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp [Payload]

def original (w : List (Query k)) := w.flatMap yes

def edits : List (Query k) → List (List Symbol)
  | [] => []
  | a :: w => (no a ++ original w) :: (edits w).map (fun v => yes a ++ v)

@[simp] theorem original_nil : original ([] : List (Query k)) = [] := rfl

theorem original_cons (a : Query k) (w : List (Query k)) :
    original (a :: w) = yes a ++ original w := rfl

theorem original_append (v w : List (Query k)) :
    original (v ++ w) = original v ++ original w := by simp [original]

theorem original_bound (w : List (Query k)) :
    (original w).length ≤ w.length * (2*k) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [original_cons, List.length_append, List.length_cons, Nat.succ_mul, yes,
        packet_length]
    have := a.val.2.isLt
    omega

@[simp] theorem edits_length (w : List (Query k)) : (edits w).length = w.length := by
  induction w <;> simp_all [edits]

theorem edit_length {w : List (Query k)} {v : List Symbol} (h : v ∈ edits w) :
    v.length = (original w).length := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons a w ih =>
    simp only [edits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨b,hb,rfl⟩
    · simp [original_cons, yes, no, packet_length]
    · simp [original_cons, ih hb]

theorem edit_old {w : List (Query k)} {v : List Symbol}
    (a : Query k) (h : v ∈ edits w) : v ++ yes a ∈ edits (w ++ [a]) := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons b w ih =>
    simp only [edits, List.mem_cons, List.mem_map] at h
    rw [List.cons_append, edits, List.mem_cons]
    rcases h with rfl | ⟨c,hc,rfl⟩
    · left
      simp [original_append, original_cons]
    · right
      exact List.mem_map.mpr ⟨_,ih hc, (List.append_assoc ..).symm⟩

theorem edit_last (w : List (Query k)) (a : Query k) :
    original w ++ no a ∈ edits (w ++ [a]) := by
  induction w with
  | nil => simp [edits]
  | cons b w ih =>
    rw [List.cons_append, edits, original_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

end Gap
