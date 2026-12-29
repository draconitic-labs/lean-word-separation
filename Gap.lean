module

public import Gap.Binary
public import Gap.Parameters

/-!
# A deterministic / nondeterministic separation gap

This file proves a finite reduction. Its two inputs are made explicit by
'ShortLaw' and 'ReturnBound'. It does not assume a separation gap. The
paper obtains the asymptotic bounds on the inputs using Xu and Regan.
-/

@[expose] public section

namespace Gap

variable {N k H B L : ℕ}

def packetBound (N k : ℕ) := sizeBound N k * (2*k) + 1

def sideBound (N k H B : ℕ) :=
  B * packetBound N k + H * (packetBound N k + B * packetBound N k)

def threshold (N k H B : ℕ) :=
  3 * sideBound N k H B + 3 * sideBound N k H B

theorem side_length {w : List (Query k)} (hw : w.length ≤ sizeBound N k)
    {xs : List (List Symbol)} (hx : xs.length ≤ B) (hn : ∀ v ∈ xs, v ∈ neutral w)
    {u : List Bool} (hu : u.length ≤ H) :
    (binary (marked w xs.flatten u)).length ≤ 3 * sideBound N k H B := by
  have ha : (original w).length + 1 ≤ packetBound N k :=
    Nat.add_le_add_right ((original_bound w).trans (Nat.mul_le_mul_right _ hw)) _
  have hb : xs.flatten.length ≤ B * packetBound N k := by
    rw [neutral_size w xs hn]
    exact Nat.mul_le_mul hx ha
  apply (binary_length _).trans
  rw [marked_length]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hb (Nat.mul_le_mul hu (Nat.add_le_add ha hb)))

def Separated (N k L : ℕ) (x y : List Bool) : Prop :=
  x.length = L ∧ y.length = L ∧ x.Perm y ∧ x ≠ y ∧ Hard N x y ∧
    Fintype.card (State k) = (k+4)*4 ∧
    run (feed k) x.reverse (ready,0) ≠ run (feed k) y.reverse (ready,0) ∧
    ∃ (R : Bool → State k → State k → Prop) (p q : State k),
      path R x p q ∧ ¬ path R y p q

theorem finish {x y : List Bool} {b c : Bool}
    (bc : b ≠ c) (hard : Hard N x y)
    (ex : run (feed k) x.reverse (ready,0) = (done b,0))
    (ey : run (feed k) y.reverse (ready,0) = (done c,0))
    (l : x.length + y.length ≤ L) :
    ∃ u v, Separated N k L u v := by
  let a := List.replicate (L - (x.length + y.length)) false
  let u := a ++ (y ++ x)
  let v := a ++ (x ++ y)
  have d : run (feed k) u.reverse (ready,0) ≠ run (feed k) v.reverse (ready,0) := by
    intro eq
    have h := congrArg Prod.fst eq
    rw [show u = (a ++ y) ++ x from (List.append_assoc ..).symm,
        show v = (a ++ x) ++ y from (List.append_assoc ..).symm,
        pad_back x _ b ex, pad_back y _ c ey] at h
    exact bc (Option.some.inj (Sum.inr.inj h))
  refine ⟨u, v, ?_, ?_, ?_, ?_, pad_hard hard a, state_count k, d, ?_⟩
  · simp [u,a]; omega
  · simp [v,a]; omega
  · exact List.Perm.append_left _ List.perm_append_comm
  · exact fun e => d (e ▸ rfl)
  · refine ⟨fun b x y => feed k b y = x, run (feed k) u.reverse (ready,0),
      (ready,0), (reversed_path _ _ _ _).mpr rfl, ?_⟩
    exact fun e => d ((reversed_path _ _ _ _).mp e).symm

/-- For every length past the explicit threshold there are two binary words,
permutations of one another, which agree on every N-state deterministic
table from every start. A (k+4)*4-state DFA separates their reversals.
An NFA with that many states separates them in forward order. -/
theorem gap (hk : N*N < 2^k) (hpos : 0 < k)
    (posLaw : ShortLaw N H)
    (bounded : ReturnBound N (2 * sizeBound N k) B)
    (length : threshold N k H B ≤ L) :
    ∃ x y, Separated N k L x y := by
  obtain ⟨w,hw,served⟩ := simultaneous hk hpos
  obtain ⟨xs,hx,hn,ret⟩ := bounded (neutral w)
    (by rw [neutral_length];exact Nat.mul_le_mul_left _ hw)
  obtain ⟨u,v,ne,he,hu,h⟩ := posLaw
  obtain ⟨i,j,b,c,bc,ij,hi,law⟩ := trim ne he h
  have li : (i ++ [b]).length ≤ H := by simp; omega
  have lj : (j ++ [c]).length ≤ H := by simp; omega
  let X := marked w xs.flatten (i ++ [b])
  let Y := marked w xs.flatten (j ++ [c])
  have hard : Hard N (binary X) (binary Y) := by
    intro D q
    rw [binary,binary,run_subst,run_subst]
    exact forward w xs.flatten served ret law _ q
  apply finish bc hard
  · rw [decode,marked_back w _ (neutral_back w xs hn)]
  · rw [decode,marked_back w _ (neutral_back w xs hn)]
  · exact (Nat.add_le_add (side_length hw hx hn li) (side_length hw hx hn lj)).trans length

end Gap
