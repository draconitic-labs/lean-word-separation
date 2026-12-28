module

public import Gap.Cover
public import Gap.Packets

/-!
# One test string for all ordered pairs of states

After any prefix, at least two payloads give the same pair of states.
A coordinate where these payloads differ supplies the next query. The
covering argument picks one list for all tables, keeping its size polynomial.
-/

@[expose] public section

namespace Gap

abbrev Request (N : ℕ) := Table Symbol (Fin N) × Fin N × Fin N
def rounds (N k : ℕ) := k * (N * 5 + 2)
def sizeBound (N k : ℕ) := rounds N k * (2^k * 2^k * k)

variable {N k : ℕ}

theorem request_count (h : N * N < 2^k) :
    Fintype.card (Request N) < 2^rounds N k := by
  have hn : N < 2^k := by
    by_cases e : N = 0
    · simpa [e] using h
    · have : N ≤ N*N := by simpa using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
      omega
  have hp : N^(N*5+2) < (2^k)^(N*5+2) :=
    Nat.pow_lt_pow_left hn (by omega)
  rw [rounds, pow_mul]
  convert hp using 1
  simp [Request, Table, Symbol, pow_add, pow_mul, sq]

def Served (w : List (Query k)) (r : Request N) : Prop :=
  ∃ v ∈ edits w,
    run r.1 (original w) r.2.1 = run r.1 v r.2.1 ∧
    run r.1 (original w) r.2.2 = run r.1 v r.2.2

theorem keep_served (w : List (Query k)) (a : Query k) (r : Request N)
    (h : Served w r) : Served (w ++ [a]) r := by
  obtain ⟨v,hv,hp,hq⟩ := h
  refine ⟨_,edit_old a hv,?_⟩
  simp only [original_append, original_cons, original_nil, List.append_nil,
    run_append, hp, hq, and_self]

theorem can_serve (hk : N * N < 2^k) (w : List (Query k)) (r : Request N) :
    ∃ a, Served (w ++ [a]) r := by
  let f (s : Payload k) :=
    (run r.1 (data s) (run r.1 (original w) r.2.1),
     run r.1 (data s) (run r.1 (original w) r.2.2))
  obtain ⟨s,t,hne,eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simpa [Payload] using hk)
  have diff : ∃ i, s i ≠ t i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := diff
  have go (x y : Payload k) (e : f x = f y) (hx : x i = true) (hy : y i = false) :
      ∃ a, Served (w ++ [a]) r := by
    let a : Query k := ⟨((x,y),i),hx,hy⟩
    refine ⟨a,_,edit_last w a,?_⟩
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    simp only [original_append, original_cons, original_nil, List.append_nil,
      yes, no, packet, run_append, a, e1, e2, and_self]
  cases hs : s i <;> cases ht : t i
  · exact (hi (hs.trans ht.symm)).elim
  · exact go t s eq.symm ht hs
  · exact go s t eq hs ht
  · exact (hi (hs.trans ht.symm)).elim

theorem simultaneous (hk : N * N < 2^k) (hpos : 0 < k) :
    ∃ w : List (Query k), w.length ≤ sizeBound N k ∧ ∀ r : Request N, Served w r := by
  let _inst : Nonempty (Query k) :=
    ⟨⟨((fun _ => true, fun _ => false), ⟨0,hpos⟩), rfl,rfl⟩⟩
  obtain ⟨w,hw,h⟩ := shortCover Served keep_served (can_serve hk) _ (request_count hk)
  exact ⟨w,hw.le.trans (Nat.mul_le_mul_left _ (query_count k)),h⟩

end Gap
