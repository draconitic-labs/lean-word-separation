module

public import Gap.Elementary
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds in terms of the binary logarithm

Take m = ⌈log₂ N⌉, t = ⌊log₄ m⌋ and k = m + ⌊m/t⌋ + 1. The reverse
machine uses at most m + ⌊m/t⌋ + 6 states. Fewer than m states can
never separate the reversals of words that agree on all N-state tables.
-/

@[expose] public section
namespace Gap.Near

variable {N m k t H B L : ℕ}

def bits (m t : ℕ) := m + m / t + 1

private theorem small_quad (h : 8 ≤ t) : (3*t+3)*t ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    nlinarith

private theorem small_sum (h : 8 ≤ t) (lo : 4^t ≤ m) (hi : m < 4^(t+1)) :
    volume (bits m t) t ≤ 2^(m/t) := by
  have ht : 0 < t := by omega
  have hk : bits m t ≤ 2^(2*t+3) := by
    have he : 2^(2*t+3) = 2*4^(t+1) := by
      rw [show 2*t+3 = 1+2*(t+1) by omega,pow_add,pow_mul]
      rfl
    have := Nat.div_le_self m t
    rw [he,bits]
    omega
  have hh : t + (2*t+3)*2^t ≤ m/t := by
    have bound : (3*t+3) * 2^t ≤ m/t := by
      rw [Nat.le_div_iff_mul_le ht,mul_right_comm]
      calc
        _ ≤ 2^t * 2^t := Nat.mul_le_mul_right _ (small_quad h)
        _ = 4^t := (mul_pow 2 2 t).symm
        _ ≤ m := lo
    have H := Nat.le_mul_of_pos_right t (Nat.two_pow_pos t)
    rw [show 3*t+3 = t+(2*t+3) by omega,add_mul] at bound
    exact (Nat.add_le_add_right H _).trans bound
  let K := bits m t
  have hp : 0 < K := Nat.succ_pos _
  calc
    volume K t ≤ 2^t * K^(2^t) := by
      have hsum := Finset.sum_le_card_nsmul (Finset.range (2^t))
        (fun i ↦ K.choose i) (K^(2^t)) (fun i hi ↦
          (Nat.choose_le_pow K i).trans (Nat.pow_le_pow_right hp (Finset.mem_range.mp hi).le))
      simpa [volume] using hsum
    _ ≤ 2^t * (2^(2*t+3))^(2^t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ = 2^(t + (2*t+3)*2^t) := by rw [← pow_mul,← pow_add]
    _ ≤ 2^(m/t) := Nat.pow_le_pow_right (by decide) hh

theorem parameters (hm : N ≤ 2^m) (h : 8 ≤ t) (lo : 4^t ≤ m) (hi : m < 4^(t+1)) :
    N * volume (bits m t) t < 2^(bits m t) ∧
    2 * N^(t+1) ≤ (2^(bits m t))^t := by
  constructor
  · apply lt_of_le_of_lt (Nat.mul_le_mul hm (small_sum h lo hi))
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  · apply le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm (t+1)))
    have hmul : m < t * (m/t + 1) := Nat.lt_mul_div_succ m (by omega)
    rw [← pow_mul,← pow_mul,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    unfold bits
    nlinarith

def exponent (N : ℕ) := Nat.log 4 (Nat.clog 2 N)
def budget (N : ℕ) := bits (Nat.clog 2 N) (exponent N)

theorem for_size (N : ℕ) (h : 4^8 ≤ Nat.clog 2 N) :
    N * volume (budget N) (exponent N) < 2^(budget N) ∧
    2 * N^(exponent N+1) ≤ (2^(budget N))^(exponent N) := by
  have hpos : Nat.clog 2 N ≠ 0 := by omega
  exact parameters (Nat.le_pow_clog (by decide : 1 < 2) N)
    ((Nat.le_log_iff_pow_le (by decide : 1 < 4) hpos).mpr h)
    (Nat.pow_log_le_self 4 hpos)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _)

def poolBound (N : ℕ) := 2 * size N (budget N) (exponent N) (rowCount N (budget N))

def cutoff (N : ℕ) :=
  threshold N (budget N) (exponent N) N.factorial ((poolBound N + 1)^(N+1))

theorem explicit_gap (hN : 0 < N) (h : 4^8 ≤ Nat.clog 2 N) (hl : cutoff N ≤ L) :
    ∃ x y, Separated N (budget N) L x y :=
  elementary hN (for_size N h).1 (for_size N h).2 hl

/-- Any reader of the reverse words needs strictly more than log₂ N states. -/
theorem optimal {x y : List Bool} (hard : Hard N x y)
    {Q : Type} [Fintype Q] (D : Table Bool Q) (q : Q)
    (diff : run D x.reverse q ≠ run D y.reverse q) : N < 2^(Fintype.card Q) := by
  classical
  by_contra! h
  obtain ⟨e⟩ : Nonempty (Finset Q ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let E := fun b (s : Finset Q) ↦ Finset.univ.filter fun p ↦ D b p ∈ s
  let F := fun b (i : Fin N) ↦ e (E b (Function.invFun e i))
  have trace (w : List Bool) (s : Finset Q) : run F w (e s) = e (run E w s) := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
      have hs : F b (e s) = e (E b s) := by simp [F,Function.leftInverse_invFun e.injective s]
      rw [run_cons,hs,ih,run_cons]
  have back (w : List Bool) (s : Finset Q) : q ∈ run E w s ↔ run D w.reverse q ∈ s := by
    induction w generalizing s with
    | nil => simp
    | cons b w ih =>
      rw [run_cons,ih,List.reverse_cons,run_append,run_cons,run_nil]
      simp [E]
  let s : Finset Q := {run D x.reverse q}
  have eq := hard F (e s)
  rw [trace,trace] at eq
  have yes := (back x s).mpr (Finset.mem_singleton_self _)
  rw [e.injective eq,back] at yes
  exact diff (Finset.mem_singleton.mp yes).symm

end Gap.Near
