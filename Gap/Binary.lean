module

public import Gap.Construction

/-!
# Binary input and an explicit reverse decoder

In reverse order a data bit b is 0b, a stop is 11 and a tag is 10b.
The decoder has four phases. After a decision, even an incomplete code
at the far left cannot change the answer.
-/

@[expose] public section

namespace Gap

def code : Symbol → List Bool
  | none => [true,true]
  | some (.inl b) => [b,false,true]
  | some (.inr b) => [b,false]

def binary (w : List Symbol) := w.flatMap code

theorem binary_length (w : List Symbol) : (binary w).length ≤ 3 * w.length := by
  induction w with
  | nil => simp [binary]
  | cons a w ih =>
    have h : (code a).length ≤ 3 := by
      rcases a with _ | (_ | _) <;> decide +revert
    change (code a ++ binary w).length ≤ _
    rw [List.length_append,List.length_cons,Nat.mul_succ]
    omega

abbrev State (k : ℕ) := Reader k × Fin 4
variable {k : ℕ}

theorem state_count (k : ℕ) : Fintype.card (State k) = (k+4)*4 := by
  simp [State,Reader,Nat.add_assoc]

def feed (k : ℕ) (b : Bool) (s : State k) : State k :=
  if s.2 = 0 then (s.1, if b then 2 else 1)
  else if s.2 = 1 then (readSym k (digit b) s.1, 0)
  else if s.2 = 2 then
    if b then (readSym k stop s.1, 0) else (s.1, 3)
  else (readSym k (tag b) s.1, 0)

theorem feed_code (a : Symbol) (q : Reader k) :
    run (feed k) (code a).reverse (q,0) = (readSym k a q, 0) := by
  rcases a with _ | (_ | _) <;> rfl

theorem decode (w : List Symbol) (q : Reader k) :
    run (feed k) (binary w).reverse (q,0) = (backwards k w q, 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change run (feed k) (code a ++ binary w).reverse _ = _
    rw [List.reverse_append,run_append,ih,feed_code,back_cons]

theorem feed_done (bits : List Bool) (b : Bool) (p : Fin 4) :
    (run (feed k) bits (done b,p)).1 = done b := by
  induction bits generalizing p with
  | nil => rfl
  | cons a bits ih =>
    have e : (feed k a (done b,p)).1 = done b := by
      unfold feed
      split_ifs <;> rfl
    rw [run_cons]
    change (run (feed k) bits ((feed k a (done b,p)).1,(feed k a (done b,p)).2)).1 = done b
    rw [e,ih]

def Hard (N : ℕ) (x y : List Bool) : Prop :=
  ∀ D : Table Bool (Fin N), ∀ p, run D x p = run D y p

/-- The two fixed words need no separate length adjustment. Swapping
the order of their concatenation also gives identical letter counts. -/
theorem pad_hard {N : ℕ} {x y : List Bool} (h : Hard N x y) (a : List Bool) :
    Hard N (a ++ (y ++ x)) (a ++ (x ++ y)) := by
  intro D p
  simp only [run_append,h D]

theorem pad_back (u v : List Bool) (b : Bool)
    (h : run (feed k) u.reverse (ready,0) = (done b,0)) :
    (run (feed k) (v ++ u).reverse (ready,0)).1 = done b := by
  rw [List.reverse_append, run_append, h, feed_done]

/-- Reachability in an automaton whose transitions are relations. -/
def path {Q : Type} (R : Bool → Q → Q → Prop) : List Bool → Q → Q → Prop
  | [], p, q => p = q
  | b :: w, p, q => ∃ r, R b p r ∧ path R w r q

theorem reversed_path {Q : Type} (D : Table Bool Q) (w : List Bool) (p q : Q) :
    path (fun b x y => D b y = x) w p q ↔ run D w.reverse q = p := by
  induction w generalizing p with
  | nil => exact eq_comm
  | cons b w ih =>
    simp only [path, ih, List.reverse_cons, run_append, run_cons, run_nil]
    simp

end Gap
