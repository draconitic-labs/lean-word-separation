module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Max

/-!
# Covering a finite set of requests by a short list

Once a request is met, appending a symbol preserves it. If each remaining
request can be met by one symbol, a greedy choice removes at least a
1/|A| fraction. Work with integer inequalities throughout.
-/

@[expose] public section

namespace Gap

variable {A R : Type} [Fintype A] [Nonempty A]

private theorem oneStep (s : List A → Finset R)
    (mono : ∀ w a, s (w ++ [a]) ⊆ s w)
    (progress : ∀ w r, r ∈ s w → ∃ a, r ∉ s (w ++ [a])) (w : List A) :
    ∃ a, Fintype.card A * (s (w ++ [a])).card + (s w).card ≤
      Fintype.card A * (s w).card := by
  classical
  let u (a : A) := s w \ s (w ++ [a])
  obtain ⟨a, _, hmax⟩ := Finset.univ.exists_max_image
    (fun a => (u a).card) Finset.univ_nonempty
  have cover : s w ⊆ Finset.univ.biUnion u := by
    intro r hr
    obtain ⟨b, hb⟩ := progress w r hr
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_sdiff.mpr ⟨hr,hb⟩⟩
  have upper := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul _ _ _ hmax)
  have hc := Finset.card_le_card (mono w a)
  simp only [u, Finset.card_univ, Finset.card_sdiff_of_subset (mono w a)] at upper
  refine ⟨a, ?_⟩
  calc
    _ ≤ _ := Nat.add_le_add_left upper _
    _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le hc]

private theorem manySteps (s : List A → Finset R)
    (mono : ∀ w a, s (w ++ [a]) ⊆ s w)
    (progress : ∀ w r, r ∈ s w → ∃ a, r ∉ s (w ++ [a])) (w : List A) (t : ℕ) :
    ∃ v, v.length = w.length + t ∧
      Fintype.card A * (s v).card + t * (s v).card ≤ Fintype.card A * (s w).card := by
  induction t with
  | zero => exact ⟨w, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨v,hv,hle⟩ := ih
    obtain ⟨a,ha⟩ := oneStep s mono progress v
    refine ⟨v ++ [a], by simp [hv, Nat.add_assoc], ?_⟩
    have hb := Finset.card_le_card (mono v a)
    have hc := Nat.mul_le_mul_left t hb
    rw [Nat.succ_mul]
    omega

theorem shortCover [Fintype R] (test : List A → R → Prop)
    (keep : ∀ w a r, test w r → test (w ++ [a]) r)
    (meet : ∀ w r, ∃ a, test (w ++ [a]) r)
    (d : ℕ) (bound : Fintype.card R < 2^d) :
    ∃ w, w.length = d * Fintype.card A ∧ ∀ r, test w r := by
  classical
  let s (w : List A) := Finset.univ.filter fun r => ¬ test w r
  have mono : ∀ w a, s (w ++ [a]) ⊆ s w := by
    intro w a r hr
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact fun e => hr (keep w a r e)
  have progress : ∀ w r, r ∈ s w → ∃ a, r ∉ s (w ++ [a]) := by
    intro w r _
    obtain ⟨a,h⟩ := meet w r
    exact ⟨a, by simp [s,h]⟩
  have half : ∀ (n : ℕ) (w : List A), (s w).card < 2^n →
      ∃ v, v.length = w.length + n * Fintype.card A ∧ ∀ r, test v r := by
    intro n
    induction n with
    | zero =>
      intro w h
      refine ⟨w, by simp, fun r => ?_⟩
      by_contra hr
      have hm : r ∈ s w := by simp [s,hr]
      have := Finset.card_pos.mpr ⟨r,hm⟩
      simp only [pow_zero] at h
      omega
    | succ n ih =>
      intro w h
      obtain ⟨v,hv,hle⟩ := manySteps s mono progress w (Fintype.card A)
      rw [← Nat.mul_add] at hle
      have hp := Nat.le_of_mul_le_mul_left hle Fintype.card_pos
      rw [pow_succ] at h
      obtain ⟨z,hz,tz⟩ := ih v (by omega)
      refine ⟨z, ?_, tz⟩
      rw [hz,hv,Nat.succ_mul]
      omega
  have initial : (s []).card < 2^d :=
    lt_of_le_of_lt (Finset.card_le_univ _) bound
  simpa using half d [] initial

end Gap
