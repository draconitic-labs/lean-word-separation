module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# A bit vector followed by a reindexing

Two machines read the same two-part message. If each machine has N states,
they can collectively store twice as many bits as one machine. But they must
update their states *separately* when reading the second part. For a short
list of reindexings, even their ordered pair of final states cannot always
determine the resulting vector.
-/

@[expose] public section
namespace Gap.Near
open Finset

abbrev Bits (k : ℕ) := Finset (Fin k)
abbrev Rows (k t r : ℕ) := Fin r → Fin t → Bits k
abbrev Address (k t r : ℕ) := (Bits t → Fin k) × Fin r
abbrev Entry (k t r : ℕ) := Bits k × Address k t r

variable {N k t r : ℕ}

def lookup (Z : Rows k t r) (a : Address k t r) (i : Fin k) : Fin k :=
  a.1 (univ.filter fun j ↦ i ∈ Z a.2 j)

def answer (Z : Rows k t r) (x : Entry k t r) : Bits k :=
  univ.filter fun i ↦ lookup Z x.2 i ∈ x.1

/-- Each decoder has N possible first states and N possible second states.
One row of the list must elude the decoder when the first state is shared. -/
def Escapes (N : ℕ) (Z : Rows k t r) : Prop :=
  ∀ D : Fin N → Fin N → Bits k, ∃ i : Fin r,
    ∀ s : Fin N, ∀ p : Fin t → Fin N, ¬ ∀ j, Z i j = D s (p j)

def volume (k t : ℕ) := ∑ i ∈ range (2^t), k.choose i

def rowCount (N k : ℕ) := k*N*N + 1

theorem exists_escapes (hN : 0 < N)
    (h : 2 * N^(t+1) ≤ (2^k)^t) :
    ∃ Z : Rows k t (rowCount N k), Escapes N Z := by
  classical
  let A := (Fin N → Fin N → Bits k) ×
    (Fin (rowCount N k) → Fin N × (Fin t → Fin N))
  let encode (p : A) : Rows k t (rowCount N k) :=
    fun i j ↦ p.1 (p.2 i).1 ((p.2 i).2 j)
  by_contra hn
  have all : Function.Surjective encode := by
    intro Z
    have bad : ¬ Escapes N Z := fun hz ↦ hn ⟨Z,hz⟩
    unfold Escapes at bad
    push Not at bad
    obtain ⟨D,hD⟩ := bad
    choose s p hp using hD
    exact ⟨(D,fun i ↦ (s i,p i)),funext fun i ↦ funext fun j ↦ (hp i j).symm⟩
  have lim := Fintype.card_le_of_surjective encode all
  have same : (((2:ℕ)^k)^N)^N = 2^(k*N*N) := by rw [pow_mul, pow_mul]
  have factor : N * N^t = N^(t+1) := (pow_succ' _ _).symm
  simp only [A, Rows, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, same, factor] at lim
  have lo := Nat.pow_le_pow_left h (rowCount N k)
  rw [mul_pow] at lo
  have pos : 0 < (N^(t+1))^(rowCount N k) :=
    Nat.pow_pos (Nat.pow_pos hN)
  have imp := Nat.le_of_mul_le_mul_right (lo.trans lim) pos
  exact (Nat.pow_lt_pow_right (show 1 < 2 by decide)
    (show k*N*N < rowCount N k from Nat.lt_succ_self _)).not_ge imp

private theorem large_shattered (C : Finset (Bits k)) (h : volume k t < C.card) :
    ∃ s : Bits k, C.Shatters s ∧ 2^t ≤ s.card := by
  by_contra! hn
  have small : C.vcDim < 2^t := by
    apply (Finset.sup_lt_iff (by exact Nat.two_pow_pos _)).mpr
    intro s hs
    exact hn s (mem_shatterer.mp hs)
  apply h.not_ge
  refine (card_le_card_shatterer C).trans (card_shatterer_le_sum_vcDim.trans ?_)
  rw [Fintype.card_fin, ← Nat.range_succ_eq_Iic, volume]
  exact sum_le_sum_of_subset (range_mono small)

theorem columns (f : Bits k → Fin N) (h : N * volume k t < 2^k) :
    ∃ s : Fin N, ∃ V : Fin t → Bits k, ∃ e : Bits t → Fin k,
      (∀ j, f (V j) = s) ∧ (∀ b j, e b ∈ V j ↔ j ∈ b) := by
  classical
  obtain ⟨s,hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f
    (n := volume k t) (by simpa [Bits] using h)
  let C := univ.filter fun b ↦ f b = s
  obtain ⟨a,ha,hsize⟩ := large_shattered C hs
  obtain ⟨e⟩ : Nonempty (Bits t ↪ ↥a) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Bits] using hsize)
  let v : Bits t → Fin k := fun b ↦ (e b).1
  have vi : Function.Injective v := Subtype.val_injective.comp e.injective
  let target (j : Fin t) := (univ.filter (fun b : Bits t ↦ j ∈ b)).image v
  have yes (j : Fin t) : target j ⊆ a := by
    intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    exact (e b).2
  choose V hV hEq using fun j ↦ ha (yes j)
  refine ⟨s,V,v,fun j ↦ (mem_filter.mp (hV j)).2,?_⟩
  intro b j
  have hv : v b ∈ a := (e b).2
  rw [← and_iff_right (b := v b ∈ V j) hv, ← mem_inter, hEq]
  constructor
  · intro hm
    obtain ⟨c,hc,hcb⟩ := mem_image.mp hm
    exact vi hcb ▸ (mem_filter.mp hc).2
  · exact fun hb ↦ mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩

/-- The two state updates may even be different functions. -/
theorem collide (Z : Rows k t r) (hz : Escapes N Z)
    (small : N * volume k t < 2^k)
    (p q : Bits k → Fin N)
    (nextP nextQ : Address k t r → Fin N → Fin N) :
    ∃ x y : Entry k t r,
      nextP x.2 (p x.1) = nextP y.2 (p y.1) ∧
      nextQ x.2 (q x.1) = nextQ y.2 (q y.1) ∧ answer Z x ≠ answer Z y := by
  classical
  let code (x : Entry k t r) := (nextP x.2 (p x.1), nextQ x.2 (q x.1))
  by_contra! hc
  let D (s u : Fin N) := if h : ∃ x, code x = (s,u) then answer Z h.choose else ∅
  have dec (x : Entry k t r) : answer Z x = D (code x).1 (code x).2 := by
    have hw : ∃ y, code y = ((code x).1,(code x).2) := ⟨x,rfl⟩
    simp only [D,dite_eq_left hw]
    exact hc x hw.choose (congrArg Prod.fst hw.choose_spec.symm)
      (congrArg Prod.snd hw.choose_spec.symm)
  obtain ⟨s,V,e,hp,hv⟩ := columns p small
  obtain ⟨i,hi⟩ := hz D
  apply hi (nextP (e,i) s) (fun j ↦ nextQ (e,i) (q (V j)))
  intro j
  have same : answer Z (V j,(e,i)) = Z i j := by
    ext a
    simp [answer,lookup,hv]
  rw [← same,dec]
  simp [code,hp]

end Gap.Near
