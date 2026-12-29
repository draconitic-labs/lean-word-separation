module

public import Gap.Pass

/-!
# An almost optimal deterministic reader for the reversals

The two inequalities on k and t are elementary. For large N they permit
k = log₂ N + O(log N / log log N) with 2^t of order √k. The return bound
and the permutation law enter as hypotheses. No separation is assumed.
-/

@[expose] public section

namespace Gap.Near

abbrev States (k : ℕ) := Option (Fin (Fintype.card (Reader k)))
abbrev Code (k : ℕ) := Compiler (Reader k) ready

theorem logical_count (k : ℕ) : Fintype.card (Reader k) = k + 4 := by
  simp [Reader,Nat.add_assoc]

theorem count (k : ℕ) : Fintype.card (States k) = k + 5 := by
  simp [States]

variable {N k t r H B L : ℕ} {Z : Rows k t r}

def encode (C : Code k) (Z : Rows k t r) (v : List (Letter k t r)) :=
  v.flatMap fun a ↦ C.word (step Z a)

theorem decode (C : Code k) (v : List (Letter k t r)) (q : Reader k) :
    run C.D (encode C Z v).reverse (some (C.e q)) = some (C.e (read Z v q)) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change run C.D (C.word (step Z a) ++ encode C Z v).reverse _ = _
    rw [List.reverse_append,run_append,ih,C.acts,read_cons]

def width (k : ℕ) := (k + 5) ^ (k + 4)

theorem encode_length (C : Code k) (v : List (Letter k t r)) :
    (encode C Z v).length ≤ v.length * width k := by
  induction v with
  | nil => simp [encode]
  | cons a v ih =>
    change (C.word (step Z a) ++ encode C Z v).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (v.length * _)]
    apply Nat.add_le_add _ ih
    have h := C.length (step Z a)
    rw [logical_count] at h
    exact h

def unitSize (N k t r : ℕ) := size N k t r * 3 + 1

def side (N k t r H B : ℕ) :=
  let p := unitSize N k t r
  (B*p + H*(p + B*p)) * width k

def threshold (N k t H B : ℕ) := 2 * side N k t (rowCount N k) H B

theorem side_length (C : Code k) {w : List (Test Z)} (hw : w.length ≤ size N k t r)
    {xs : List (List (Letter k t r))} (hx : xs.length ≤ B) (hn : ∀ v ∈ xs, v ∈ pool w)
    {u : List Bool} (hu : u.length ≤ H) :
    (encode C Z (marked w xs.flatten u)).length ≤ side N k t r H B := by
  have ha : (original w).length + 1 ≤ unitSize N k t r := by
    rw [original_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) _
  have hb : xs.flatten.length ≤ B * unitSize N k t r := by
    rw [pool_size w xs hn]
    exact Nat.mul_le_mul hx ha
  apply (encode_length C _).trans
  rw [marked_length]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add hb (Nat.mul_le_mul hu (Nat.add_le_add ha hb)))

theorem pad (C : Code k) (n : ℕ) :
    run C.D (List.replicate n true).reverse (some (C.e ready)) = some (C.e ready) := by
  rw [List.reverse_replicate]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,run_cons,C.looped,ih]

def Separated (N k L : ℕ) (x y : List Bool) : Prop :=
  x.length = L ∧ y.length = L ∧ x.Perm y ∧ x ≠ y ∧ Hard N x y ∧
    Fintype.card (States k) = k + 5 ∧
    (∃ (D : Table Bool (States k)) (q : States k), run D x.reverse q ≠ run D y.reverse q) ∧
    ∃ (R : Bool → States k → States k → Prop) (p q : States k),
      path R x p q ∧ ¬ path R y p q

theorem finish (C : Code k) {x y : List (Letter k t r)} {b c : Bool}
    (bc : b ≠ c) (hard : Hard N (encode C Z x) (encode C Z y))
    (ex : read Z x ready = done b) (ey : read Z y ready = done c)
    (l : (encode C Z x).length + (encode C Z y).length ≤ L) :
    ∃ u v, Separated N k L u v := by
  let X := encode C Z x
  let Y := encode C Z y
  let a := List.replicate (L - (X.length + Y.length)) true
  let u := (Y ++ X) ++ a
  let v := (X ++ Y) ++ a
  let q := some (C.e ready)
  have d : run C.D u.reverse q ≠ run C.D v.reverse q := by
    intro e
    simp only [u,v,X,Y,List.reverse_append,run_append,q,a,pad,decode,ex,ey,locked] at e
    exact bc (Option.some.inj (Sum.inr.inj (C.e.injective (Option.some.inj e))))
  change X.length + Y.length ≤ L at l
  refine ⟨u,v,?_,?_,?_,?_,?_,count k,⟨C.D,q,d⟩,?_⟩
  · simp [u,a]; omega
  · simp [v,a]; omega
  · exact List.Perm.append_right _ List.perm_append_comm
  · exact fun e ↦ d (e ▸ rfl)
  · intro D p
    simp only [u,v,X,Y,run_append,hard D]
  · refine ⟨fun b i j ↦ C.D b j = i,run C.D u.reverse q,q,
      (reversed_path _ _ _ _).mpr rfl,?_⟩
    exact fun e ↦ d ((reversed_path _ _ _ _).mp e).symm

/-- The binary separation theorem. Every N-state forward deterministic table
agrees on x and y from every start. A (k+5)-state deterministic table
separates the reversals. Its transpose separates the originals with one
start and one final state. Both words have length L and equal letter counts. -/
theorem gap (hN : 0 < N) (volumeBound : N * volume k t < 2^k)
    (rowsBound : 2 * N^(t+1) ≤ (2^k)^t) (posLaw : ShortLaw N H)
    (bounded : ReturnBound N k t (rowCount N k) (2 * size N k t (rowCount N k)) B)
    (length : threshold N k t H B ≤ L) :
    ∃ x y, Separated N k L x y := by
  obtain ⟨Z,hz⟩ := exists_escapes hN rowsBound
  obtain ⟨w,hw,served⟩ := simultaneous hN hz volumeBound
  obtain ⟨xs,hx,hn,ret⟩ := bounded (pool w)
    (by rw [pool_length]; exact Nat.mul_le_mul_left _ hw)
  obtain ⟨u,v,ne,he,hu,h⟩ := posLaw
  obtain ⟨i,j,b,c,bc,ij,hi,law⟩ := trim ne he h
  have li : (i ++ [b]).length ≤ H := by simp; omega
  have lj : (j ++ [c]).length ≤ H := by simp; omega
  obtain ⟨C⟩ := compiler (ready : Reader k) (by rw [logical_count]; omega)
  let X := marked w xs.flatten (i ++ [b])
  let Y := marked w xs.flatten (j ++ [c])
  have hard : Hard N (encode C Z X) (encode C Z Y) := by
    intro D q
    rw [encode,encode,run_subst,run_subst]
    exact forward w xs.flatten served ret law _ q
  apply finish C bc hard
  · exact marked_back w _ (silent w xs hn) i b
  · exact marked_back w _ (silent w xs hn) j c
  · rw [threshold,two_mul] at length
    exact (Nat.add_le_add (side_length C hw hx hn li) (side_length C hw hx hn lj)).trans length

end Gap.Near
