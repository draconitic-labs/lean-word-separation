module

public import Gap.Packets
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Simulating the full transformation monoid over a binary alphabet

One extra temporary state suffices. The two letters implement a cycle,
a swap followed by the cycle, and a rank-defect-one idempotent. The words
are shortened by deleting repeated prefixes in the space of partial runs.
-/

@[expose] public section

namespace Gap.Near
open Equiv Finset

variable {Q : Type}

def Implements (D : Table Bool (Option Q)) (f : Q → Q) : Prop :=
  ∃ w, ∀ x, run D w (some x) = some (f x)

namespace Implements
variable {D : Table Bool (Option Q)} {f g : Q → Q}

theorem ident : Implements D (fun x ↦ x) := ⟨[],fun _ ↦ rfl⟩

theorem comp (hf : Implements D f) (hg : Implements D g) :
    Implements D (fun x ↦ f (g x)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨v ++ u, fun x ↦ by rw [run_append,hv,hu]⟩

theorem perm_pow {σ : Perm Q} (h : Implements D σ) (n : ℕ) :
    Implements D ⇑(σ^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ident
  | succ n ih => rw [pow_succ]; exact ih.comp h

theorem perm_inv [Fintype Q] {σ : Perm Q} (h : Implements D σ) :
    Implements D ⇑σ⁻¹ := by
  have he : σ^(orderOf σ - 1) = σ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos σ),pow_orderOf_eq_one]
  rw [← he]
  exact h.perm_pow _

theorem all_perm [DecidableEq Q] [Fintype Q] {σ : Perm Q}
    (hc : σ.IsCycle) (hs : σ.support = univ) (a : Q)
    (hσ : Implements D σ) (ht : Implements D (swap a (σ a))) (π : Perm Q) :
    Implements D π := by
  have hp : π ∈ Subgroup.closure ({σ,swap a (σ a)} : Set (Perm Q)) := by
    rw [Perm.closure_cycle_adjacent_swap hc hs a]
    exact Subgroup.mem_top _
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with h|h
    · exact (show x = σ from h).symm ▸ hσ
    · exact (show x = swap a (σ a) from h).symm ▸ ht
  | one => exact ident
  | mul x y _ _ h₁ h₂ => exact h₁.comp h₂
  | inv x _ ih => exact ih.perm_inv

variable [DecidableEq Q]

def foldPoint (x y u : Q) : Q := if u = x then y else u

private theorem pair_perm (x y z a : Q) (h : x ≠ y) (g : z ≠ a) :
    ∃ π : Perm Q, π x = z ∧ π y = a := by
  let p := swap x z
  have hx : p x = z := swap_apply_left _ _
  have hy : z ≠ p y := hx ▸ p.injective.ne h
  refine ⟨swap (p y) a * p,?_,?_⟩
  · rw [Perm.mul_apply,hx,swap_apply_of_ne_of_ne hy g]
  · rw [Perm.mul_apply,swap_apply_left]

theorem all_folds {z a : Q} (hne : z ≠ a)
    (hp : ∀ π : Perm Q, Implements D π) (hf : Implements D (foldPoint z a))
    {x y : Q} (h : x ≠ y) : Implements D (foldPoint x y) := by
  obtain ⟨π,hx,hy⟩ := pair_perm x y z a h hne
  have he : foldPoint x y = fun u ↦ π⁻¹ (foldPoint z a (π u)) := by
    funext u
    by_cases hu : u = x
    · subst u
      simp [foldPoint,hx,← hy]
    · have hn : π u ≠ z := hx ▸ π.injective.ne hu
      simp [foldPoint,hu,hn]
  rw [he]
  exact (hp π⁻¹).comp (hf.comp (hp π))

theorem all_maps [Fintype Q] (hp : ∀ π : Perm Q, Implements D π)
    (hf : ∀ {x y : Q}, x ≠ y → Implements D (foldPoint x y))
    (f : Q → Q) : Implements D f := by
  by_cases hi : Function.Injective f
  · exact hp (Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩)
  have ns : ¬ Function.Surjective f := mt Finite.injective_iff_surjective.mpr hi
  unfold Function.Surjective at ns
  unfold Function.Injective at hi
  push Not at ns hi
  obtain ⟨v,hv⟩ := ns
  obtain ⟨x,y,hxy,hne⟩ := hi
  let g := fun u ↦ if u = x then v else f u
  have he : f = fun u ↦ g (foldPoint x y u) := by
    funext u
    by_cases hu : u = x
    · subst u
      simp [g,foldPoint,hne.symm,hxy]
    · simp [g,foldPoint,hu]
  have sub : univ.image f ⊂ univ.image g := by
    constructor
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨foldPoint x y j,mem_univ _,(congrFun he j).symm⟩
    · intro h
      obtain ⟨u,_,hu⟩ := mem_image.mp
        (h (mem_image.mpr ⟨x,mem_univ _,show g x = v by simp [g]⟩))
      exact hv u hu
  have hg := all_maps hp hf g
  rw [he]
  exact hg.comp (hf hne)
termination_by Fintype.card Q - (univ.image f).card
decreasing_by
  have lt := card_lt_card sub
  have le : (univ.image g).card ≤ Fintype.card Q := card_le_univ _
  change Fintype.card Q - (univ.image g).card < Fintype.card Q - (univ.image f).card
  omega

end Implements

open Implements

private def machine (σ : Perm Q) (a z : Q) [DecidableEq Q] : Table Bool (Option Q)
  | false, some x => some (σ x)
  | false, none => some (σ z)
  | true, some x => if x = z then none else some (swap a (σ a) x)
  | true, none => some a

private theorem universal [DecidableEq Q] [Fintype Q] {σ : Perm Q}
    (hc : σ.IsCycle) (hs : σ.support = univ) {a z : Q}
    (hza : z ≠ a) (hzb : z ≠ σ a) (f : Q → Q) :
    Implements (machine σ a z) f := by
  let D := machine σ a z
  let τ := swap a (σ a)
  have hz : τ z = z := swap_apply_of_ne_of_ne hza hzb
  have hσ : Implements D σ := ⟨[false],fun x ↦ rfl⟩
  have hsτ : Implements D (fun x ↦ σ (τ x)) := by
    refine ⟨[true,false],fun x ↦ ?_⟩
    by_cases hx : x = z
    · subst x
      simp [D,machine,hz]
    · simp [D,machine,hx,τ]
  have hτ : Implements D τ := by
    simpa using hσ.perm_inv.comp hsτ
  have hf : Implements D (foldPoint z a) := by
    refine ⟨[true,true],fun x ↦ ?_⟩
    by_cases hx : x = z
    · subst x
      simp [D,machine,foldPoint]
    · have ht : τ x ≠ z := hz ▸ τ.injective.ne hx
      simp [D,machine,foldPoint,hx,show swap a (σ a) x ≠ z from ht]
  have hp := all_perm hc hs a hσ hτ
  exact all_maps hp (all_folds hza hp hf) f

/-- A minimal word has different partial maps at all its prefixes. -/
theorem short [Fintype Q] {D : Table Bool (Option Q)} {f : Q → Q}
    (h : Implements D f) :
    ∃ w : List Bool, w.length ≤ (Fintype.card Q + 1) ^ Fintype.card Q ∧
      ∀ x, run D w (some x) = some (f x) := by
  classical
  let P := fun n ↦ ∃ w : List Bool, w.length = n ∧ ∀ x, run D w (some x) = some (f x)
  have ex : ∃ n, P n := by
    obtain ⟨w,hw⟩ := h
    exact ⟨_,w,rfl,hw⟩
  obtain ⟨w,len,hw⟩ := Nat.find_spec ex
  let F := fun i : Fin w.length ↦ fun x ↦ run D (w.take i.val) (some x)
  have lo (i j : Fin w.length) (he : F i = F j) : j.val ≤ i.val := by
    have hf (x : Q) : run D (w.take i.val ++ w.drop j.val) (some x) = some (f x) := by
      rw [run_append,show run D (w.take i.val) (some x) = run D (w.take j.val) (some x)
        from congrFun he x,← run_append,List.take_append_drop,hw]
    have hmin := Nat.find_min' ex
      (m := (w.take i.val ++ w.drop j.val).length) ⟨_,rfl,hf⟩
    rw [← len,List.length_append,List.length_take,List.length_drop] at hmin
    omega
  have hi : Function.Injective F :=
    fun i j he ↦ Fin.ext (le_antisymm (lo j i he.symm) (lo i j he))
  exact ⟨w,by simpa using Fintype.card_le_of_injective F hi,hw⟩

/-- Code words are written in forward order and executed from right to left.
The chosen start state also has a loop on one unused padding symbol. -/
structure Compiler (Q : Type) [Fintype Q] (start : Q) where
  D : Table Bool (Option (Fin (Fintype.card Q)))
  e : Q ≃ Fin (Fintype.card Q)
  looped : D true (some (e start)) = some (e start)
  word : (Q → Q) → List Bool
  length : ∀ f, (word f).length ≤ (Fintype.card Q + 1) ^ Fintype.card Q
  acts : ∀ f x, run D (word f).reverse (some (e x)) = some (e (f x))

theorem compiler [Fintype Q] (start : Q) (h : 4 ≤ Fintype.card Q) :
    Nonempty (Compiler Q start) := by
  let m := Fintype.card Q
  let a : Fin m := ⟨0,by omega⟩
  let σ := finRotate m
  have hc : σ.IsCycle := isCycle_finRotate_of_le (by omega)
  have hs : σ.support = univ := support_finRotate_of_le (by omega)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,σ a}) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ,Fintype.card_fin]; omega))
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,σ a,z}) (t := univ)
    (card_le_three.trans_lt (by rw [card_univ,Fintype.card_fin]; omega))
  simp only [mem_insert,mem_singleton,not_or] at hz hu
  let D := machine σ a z
  let e₀ := Fintype.equivFin Q
  let e := e₀.trans (swap (e₀ start) u)
  let g (f : Q → Q) (i : Fin m) := e (f (e.symm i))
  choose w hw ha using fun f ↦ short (universal hc hs hz.1 hz.2 (g f))
  refine ⟨D,e,?_,fun f ↦ (w f).reverse,?_,?_⟩
  · have hu' : e start = u := swap_apply_left _ _
    rw [hu']
    simp [D,machine,hu.2.2,swap_apply_of_ne_of_ne hu.1 hu.2.1]
  · exact fun f ↦ by simpa [m] using hw f
  · intro f x
    simp [D,ha,g]

end Gap.Near
