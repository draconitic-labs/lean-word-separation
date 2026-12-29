module

public import Gap.Near
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Perm

/-!
# A fully elementary length bound

Starting with the empty word W, replace W by W followed by aW for
each letter a, in list order. On a fixed table either the rank drops
or every aW already permutes the image of W. In the second case the
permutation property persists on all later rounds. Thus N+1 rounds
suffice simultaneously on every N-state table.

This costs exponential length. The shorter bound quoted in the paper
uses the common return lemma instead.
-/

@[expose] public section
namespace Gap.Near

variable {α : Type} {N k t r : ℕ}

namespace Return

def extend (xs w : List α) := w ++ xs.flatMap (fun a ↦ a :: w)

def seq (xs : List α) : ℕ → List α
  | 0 => []
  | n+1 => extend xs (seq xs n)

theorem mem (xs : List α) (n : ℕ) (a : α) (ha : a ∈ seq xs n) : a ∈ xs := by
  induction n with
  | zero => simp [seq] at ha
  | succ n ih =>
    simp only [seq,extend,List.mem_append,List.mem_flatMap,List.mem_cons] at ha
    rcases ha with h | ⟨b,hb,h|h⟩
    · exact ih h
    · exact h ▸ hb
    · exact ih h

theorem length (xs : List α) (n : ℕ) : (seq xs n).length + 1 = (xs.length+1)^n := by
  have len (w : List α) : (xs.flatMap (fun a ↦ a :: w)).length =
      xs.length * (w.length + 1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seq,extend,List.length_append,len,pow_succ',← ih,Nat.succ_mul]
    omega

variable (D : Table α (Fin N))

def reach (w : List α) := Set.range (run D w)

def action (w : List α) : Table α (Fin N) := fun a ↦ run D (a :: w)

def Stable (xs w : List α) : Prop := ∀ a ∈ xs, action D w a '' reach D w = reach D w

theorem reach_extend (xs w : List α) :
    reach D (extend xs w) = run (action D w) xs '' reach D w := by
  have h : run D (extend xs w) = run (action D w) xs ∘ run D w := by
    funext p
    rw [extend,run_append,run_subst]
    rfl
  rw [reach,h,Set.range_comp]
  rfl

theorem closed (w : List α) (a : α) (S : Set (Fin N)) :
    action D w a '' S ⊆ reach D w := by
  rintro _ ⟨p,_,rfl⟩
  exact ⟨D a p,rfl⟩

theorem closed_word (w ys : List α) (S : Set (Fin N)) (h : S ⊆ reach D w) :
    run (action D w) ys '' S ⊆ reach D w := by
  induction ys generalizing S with
  | nil =>
    rintro _ ⟨p,hp,rfl⟩
    exact h hp
  | cons a ys ih =>
    have e : run (action D w) (a :: ys) = run (action D w) ys ∘ action D w a := rfl
    rw [e,Set.image_comp]
    exact ih _ (closed D w a S)

theorem shrinks (xs w : List α) : reach D (extend xs w) ⊆ reach D w := by
  rw [reach_extend]
  exact closed_word D _ _ _ (Set.Subset.refl _)

theorem unchanged (xs w : List α) :
    run (action D w) xs '' reach D w = reach D w ↔ Stable D xs w := by
  induction xs with
  | nil =>
    have h : run (action D w) [] = id := rfl
    simp [h,Stable]
  | cons a xs ih =>
    have e : run (action D w) (a :: xs) = run (action D w) xs ∘ action D w a := rfl
    rw [e,Set.image_comp]
    constructor
    · intro same
      have full : action D w a '' reach D w = reach D w := by
        apply Set.eq_of_subset_of_ncard_le (closed D _ _ _)
        nth_rw 1 [← same]
        exact Set.ncard_image_le
      rw [full] at same
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact full
      · exact ih.mp same b h
    · intro h
      rw [h a (by simp)]
      exact ih.mpr (fun b hb ↦ h b (List.mem_cons_of_mem a hb))

theorem persists {xs w : List α} (h : Stable D xs w) : Stable D xs (extend xs w) := by
  have same := (unchanged D xs w).mpr h
  have hr : reach D (extend xs w) = reach D w := (reach_extend D xs w).trans same
  intro a ha
  have e : action D (extend xs w) a = run (action D w) xs ∘ action D w a := by
    funext p
    change run D (extend xs w) (D a p) = _
    rw [extend,run_append,run_subst]
    rfl
  rw [hr,e,Set.image_comp,h a ha,same]

theorem success (xs : List α) : Stable D xs (seq xs (N+1)) := by
  have aux (n : ℕ) : Stable D xs (seq xs n) ∨ (reach D (seq xs n)).ncard + n ≤ N := by
    induction n with
    | zero =>
      right
      simpa using Set.ncard_le_card (reach D (seq xs 0))
    | succ n ih =>
      rw [seq]
      by_cases h : Stable D xs (seq xs n)
      · exact Or.inl (persists D h)
      right
      have hne : reach D (extend xs (seq xs n)) ≠ reach D (seq xs n) := by
        rw [Ne,reach_extend,unchanged]
        exact h
      have lt : (reach D (extend xs (seq xs n))).ncard < (reach D (seq xs n)).ncard :=
        lt_of_not_ge (fun hge ↦ hne (Set.eq_of_subset_of_ncard_le (shrinks D _ _) hge))
      have := ih.resolve_left h
      omega
  exact (aux (N+1)).resolve_right (by omega)

end Return

theorem elementary_return (N k t r M : ℕ) :
    ReturnBound N k t r M ((M+1)^(N+1)) := by
  intro xs hx
  let w := Return.seq xs (N+1)
  refine ⟨w,?_,Return.mem xs (N+1),?_⟩
  · exact (Nat.le_succ w.length).trans
      ((Return.length xs (N+1)).le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _))
  intro D u hu
  let A := fun v : List (Letter k t r) ↦ run D v
  have he : run A w = run D w.flatten := by
    funext p
    simpa [A] using (run_subst D id w p).symm
  have hh : run D (u ++ w.flatten) = Return.action A w u := by
    funext p
    rw [run_append,← he]
    rfl
  change Set.InjOn (run D (u ++ w.flatten)) (Set.range (run D w.flatten))
  rw [hh,← he]
  have eq := Return.success A xs u hu
  exact Set.injOn_of_ncard_image_eq (congrArg Set.ncard eq)

theorem factorial_law (N : ℕ) : ShortLaw N N.factorial := by
  have hn := Nat.factorial_pos N
  have acts (T : Table Bool (Fin N)) (hi : ∀ b, Function.Injective (T b))
      (b : Bool) (p : Fin N) : run T (List.replicate N.factorial b) p = p := by
    let σ := Equiv.ofBijective (T b) ⟨hi b,Finite.injective_iff_surjective.mp (hi b)⟩
    have aux (n : ℕ) (q : Fin N) : run T (List.replicate n b) q = (σ^n) q := by
      induction n generalizing q with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,run_cons,ih,pow_succ,Equiv.Perm.mul_apply]
        rfl
    have hs : σ ^ N.factorial = 1 := by
      simpa only [Fintype.card_perm,Fintype.card_fin] using pow_card_eq_one (x := σ)
    rw [aux,hs]
    rfl
  refine ⟨List.replicate N.factorial false,List.replicate N.factorial true,?_,
    by simp,by simp,fun T hi p ↦ (acts T hi _ p).trans (acts T hi _ p).symm⟩
  intro he
  have e := congrArg List.head? he
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hm,List.replicate_succ,List.replicate_succ] at e
  simp at e

/-- The unconditional result with an elementary, larger threshold. -/
theorem elementary (hN : 0 < N) (volumeBound : N * volume k t < 2^k)
    (rowsBound : 2 * N^(t+1) ≤ (2^k)^t) {L : ℕ}
    (length : threshold N k t N.factorial
      ((2 * size N k t (rowCount N k) + 1)^(N+1)) ≤ L) :
    ∃ x y, Separated N k L x y :=
  gap hN volumeBound rowsBound (factorial_law N) (elementary_return _ _ _ _ _) length

end Gap.Near
