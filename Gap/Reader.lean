module

public import Gap.Packets

/-!
# A small deterministic reader working from the right

A positive counter records how far away the tested bit is. Zero means that
all tests since the last tag have succeeded. After a failed test we ignore
everything up to the next tag. The first tag preceded (in reading order)
by successful tests supplies the irrevocable answer.
-/

@[expose] public section

namespace Gap

abbrev Reader (k : ℕ) := Fin (k+1) ⊕ Option Bool
variable {k : ℕ}
def ready : Reader k := .inl 0
def failed : Reader k := .inr none
def done (b : Bool) : Reader k := .inr (some b)

def readSym (k : ℕ) : Table Symbol (Reader k)
  | _, .inr (some b) => done b
  | some (.inl _), .inr none => ready
  | _, .inr none => failed
  | some (.inl b), .inl _ => done b
  | none, .inl _ => .inl ⟨k, Nat.lt_succ_self k⟩
  | some (.inr b), .inl c =>
      if c.val = 1 ∧ b = false then failed else .inl ⟨c.val-1, by omega⟩

def backwards (k : ℕ) (w : List Symbol) (q : Reader k) :=
  w.foldr (readSym k) q

theorem backwards_run (w : List Symbol) (q : Reader k) :
    run (readSym k) w.reverse q = backwards k w q := List.foldl_reverse

@[simp] theorem back_nil (q : Reader k) : backwards k [] q = q := rfl
theorem back_cons (a : Symbol) (w : List Symbol) (q : Reader k) :
    backwards k (a :: w) q = readSym k a (backwards k w q) := rfl
theorem back_append (v w : List Symbol) (q : Reader k) :
    backwards k (v ++ w) q = backwards k v (backwards k w q) :=
  List.foldr_append

@[simp] theorem back_done (w : List Symbol) (b : Bool) :
    backwards k w (done b) = done b := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [back_cons,ih]; rfl

@[simp] theorem back_bits_ready (w : List Bool) :
    backwards k (w.map digit) ready = ready := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons,back_cons,ih]; rfl

@[simp] theorem back_bits_fail (w : List Bool) :
    backwards k (w.map digit) failed = failed := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons,back_cons,ih]; rfl

theorem count_down (w : List Bool) (h : w.length < k) :
    backwards k (w.map digit) (.inl ⟨k,Nat.lt_succ_self k⟩) =
      .inl ⟨k-w.length,by omega⟩ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,back_cons,ih (by simp at h;omega)]
    simp only [List.length_cons] at h ⊢
    simp [readSym, digit, show k - w.length ≠ 1 by omega, Nat.sub_sub]

theorem packet_decomp (s : Payload k) (i : Fin k) :
    ∃ l r : List Bool, r.length + 1 = k ∧
      packet s i = l.map digit ++ digit (s i) :: (r.map digit ++ [stop]) := by
  let x := List.ofFn s
  have hi : i.val < x.length := by simp [x]
  refine ⟨x.take i.val, x.drop (i.val+1) ++ List.replicate i.val false, ?_, ?_⟩
  · simp [x]
    omega
  · have ex : x = x.take i.val ++ x[i.val] :: x.drop (i.val+1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have eq : x[i.val] = s i := by simp [x]
    change x.map digit ++ _ = _
    conv_lhs => lhs; rw [ex]
    simp [eq]

theorem good_packet (s : Payload k) (i : Fin k) :
    backwards k (packet s i) ready = if s i then ready else failed := by
  obtain ⟨l,r,hr,e⟩ := packet_decomp s i
  rw [e,back_append,back_cons,back_append]
  change backwards k _ (readSym _ _ (backwards k _ (.inl ⟨k,Nat.lt_succ_self k⟩))) = _
  rw [count_down r (by omega)]
  cases hs : s i <;> simp [digit, readSym, show k - r.length = 1 by omega]
  exact back_bits_ready l

@[simp] theorem packet_failed (s : Payload k) (i : Fin k) :
    backwards k (packet s i) failed = failed := by
  obtain ⟨l,r,_,e⟩ := packet_decomp s i
  rw [e,back_append,back_cons,back_append]
  change backwards k _ (readSym _ _ (backwards k _ failed)) = _
  rw [back_bits_fail]
  exact back_bits_fail l

@[simp] theorem original_ready (w : List (Query k)) :
    backwards k (original w) ready = ready := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [original_cons, back_append, ih, yes, good_packet, a.property.1]

@[simp] theorem original_failed (w : List (Query k)) :
    backwards k (original w) failed = failed := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [original_cons, back_append, ih, yes]

theorem edit_fails {w : List (Query k)} {v : List Symbol} (h : v ∈ edits w) :
    backwards k v ready = failed := by
  induction w generalizing v with
  | nil => simp [edits] at h
  | cons a w ih =>
    simp only [edits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨b,hb,rfl⟩
    · simp [back_append, no, good_packet, a.property.2]
    · simp [back_append, ih hb, yes]

end Gap
