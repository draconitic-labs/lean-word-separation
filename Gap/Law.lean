module

public import Gap.Packets
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Set.Function

/-!
# From a permutation identity to a law on an invariant image

The input identity need only hold for injective maps of Fin N. Cancel any
common suffix, then extend restricted maps by the identity off the image.
-/

@[expose] public section

namespace Gap

def Law (N : ℕ) (u v : List Bool) : Prop :=
  ∀ T : Table Bool (Fin N), (∀ b, Function.Injective (T b)) →
    ∀ q, run T u q = run T v q

def ShortLaw (N H : ℕ) : Prop :=
  ∃ u v : List Bool, u ≠ v ∧ u.length = v.length ∧ u.length ≤ H ∧ Law N u v

variable {N H : ℕ}

theorem trim {u v : List Bool}
    (hne : u ≠ v) (eq : u.length = v.length) (h : Law N u v) :
    ∃ x y : List Bool, ∃ b c : Bool, b ≠ c ∧ x.length = y.length ∧
      x.length+1 ≤ u.length ∧ Law N (x ++ [b]) (y ++ [c]) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    have : v = [] := by simpa using eq.symm
    exact (hne this.symm).elim
  | append_singleton x b ih =>
    cases v using List.reverseRecOn with
    | nil => simp at eq
    | append_singleton y c =>
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_right_cancel_iff] at eq
      by_cases e : b = c
      · subst c
        have hl : Law N x y := by
          intro T inj q
          apply inj b
          simpa only [run_append,run_cons,run_nil] using h T inj q
        obtain ⟨s,t,i,j,hn,hs,ht,hf⟩ := ih (fun ne => hne (ne ▸ rfl)) eq hl
        exact ⟨s,t,i,j,hn,hs,by simp; omega,hf⟩
      · exact ⟨x,y,b,c,e,eq,by simp,h⟩

theorem law_on_image {u v : List Bool} (law : Law N u v)
    (S : Set (Fin N)) (T : Table Bool (Fin N))
    (inside : ∀ b, Set.MapsTo (T b) S S) (one : ∀ b, Set.InjOn (T b) S)
    {q : Fin N} (hq : q ∈ S) : run T u q = run T v q := by
  classical
  let f : Table Bool (Fin N) := fun b x => if x ∈ S then T b x else x
  have inj (b : Bool) : Function.Injective (f b) := by
    intro x y e
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f,hx,hy] at e
    · exact one b hx hy e
    · exact (hy (e ▸ inside b hx)).elim
    · exact (hx (e.symm ▸ inside b hy)).elim
    · exact e
  have restrict (w : List Bool) (p : Fin N) (hp : p ∈ S) : run f w p = run T w p := by
    induction w generalizing p with
    | nil => rfl
    | cons b w ih =>
      rw [run_cons, run_cons, show f b p = T b p from ite_eq_left hp]
      exact ih _ (inside b hp)
  rw [← restrict u q hq, ← restrict v q hq, law f inj q]

end Gap
