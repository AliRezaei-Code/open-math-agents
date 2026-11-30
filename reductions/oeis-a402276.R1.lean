import OMAStatements.S_oeis_a402276

-- Reduction oeis-a402276.R1 of A402276: Number of primes in the n-th maximal cluster of primes with consecutive gaps at most 10.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a402276_R1

/-- Existence of an admissible 30-tuple of nonnegative integers `h : Fin 30 → ℕ` with `h 0 = 0`,
strictly increasing steps `h (k + 1) ≤ h k + 10`, and diameter `h 29 ≤ 238` (i.e. for every prime `p`,
`h` omits at least one residue class modulo `p`). -/
def H1 : Prop :=
  ∃ h : Fin 30 → ℕ,
    h ⟨0, by omega⟩ = 0 ∧
    (∀ k : ℕ, (hk : k < 29) → h ⟨k, by omega⟩ < h ⟨k + 1, by omega⟩ ∧
      h ⟨k + 1, by omega⟩ ≤ h ⟨k, by omega⟩ + 10) ∧
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ k : Fin 30, h k % p ≠ r)

/-- Prime 30-tuples realization (Dickson / Hardy-Littlewood k-tuples conjecture for 30-tuples):
for every admissible 30-tuple `h : Fin 30 → ℕ`, there exists `n > 113` such that `n + h k` is prime
for all `k : Fin 30`. -/
def H2 : Prop :=
  ∀ h : Fin 30 → ℕ,
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ k : Fin 30, h k % p ≠ r) →
    ∃ n : ℕ, 113 < n ∧ ∀ k : Fin 30, (n + h k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402276.main := by
  intro h1 h2
  obtain ⟨h, h0, hstep, hadm⟩ := h1
  obtain ⟨n, hn113, hprime⟩ := h2 h hadm
  -- Let `i` be the prime index of `n = n + h 0`.
  have hn_prime : n.Prime := by
    have := hprime ⟨0, by omega⟩
    rwa [h0, add_zero] at this
  have hinf : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
  have h_ex : ∃ i : ℕ, Nat.nth Nat.Prime i = n := by
    refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn_prime⟩
  obtain ⟨i, hi⟩ := h_ex
  refine ⟨i, hi.symm ▸ hn113, ?_⟩
  -- Show by induction on `k` (or directly via monotonicity) that for every `k < 30`,
  -- `Nat.nth Nat.Prime (i + k) ≤ n + h k`.
  -- Wait: consecutive primes between `n` and `n + h 29` can only have SMALLER gaps!
  -- Even simpler: prove that for every `j < 29`, there is a prime in `(p_{i+j}, p_{i+j} + 10]`!
  have hle_nth : ∀ k : ℕ, (hk : k < 30) → Nat.nth Nat.Prime (i + k) ≤ n + h ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      simp [hi]
    | succ k ih =>
      have hprev := ih (by omega)
      have hlt_k : h ⟨k, by omega⟩ < h ⟨k + 1, hk⟩ := (hstep k (by omega)).1
      have hlt_p : Nat.nth Nat.Prime (i + k) < n + h ⟨k + 1, hk⟩ := by omega
      have hp_next : (n + h ⟨k + 1, hk⟩).Prime := hprime ⟨k + 1, hk⟩
      -- `Nat.nth Nat.Prime (i + k + 1)` is the least prime strictly greater than `Nat.nth Nat.Prime (i + k)`.
      have hidx_lt : i + k < Nat.count Nat.Prime (n + h ⟨k + 1, hk⟩) := by
        have hcount_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, hk⟩)) = n + h ⟨k + 1, hk⟩ :=
          Nat.nth_count hp_next
        by_contra hge
        have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, hk⟩)) ≤ Nat.nth Nat.Prime (i + k) :=
          Nat.nth_monotone hinf (not_lt.mp hge)
        omega
      have hle_idx : i + k + 1 ≤ Nat.count Nat.Prime (n + h ⟨k + 1, hk⟩) := by omega
      calc
        Nat.nth Nat.Prime (i + (k + 1)) = Nat.nth Nat.Prime (i + k + 1) := by ring_nf
        _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, hk⟩)) := Nat.nth_monotone hinf hle_idx
        _ = n + h ⟨k + 1, hk⟩ := Nat.nth_count hp_next
  -- Now for any `j < 29`, let `p = Nat.nth Nat.Prime (i + j)`.
  -- We have `n = n + h 0 ≤ p ≤ n + h j < n + h 29`.
  -- Pick the largest `k < 29` with `n + h k ≤ p`; then `p < n + h (k + 1) ≤ n + h k + 10 ≤ p + 10`,
  -- and `n + h (k + 1)` is a prime in `(p, p + 10]`, so `Nat.nth Nat.Prime (i + j + 1) ≤ n + h (k + 1) ≤ p + 10`!
  intro j hj
  set p := Nat.nth Nat.Prime (i + j) with hp_def
  have hp_ge_n : n ≤ p := by
    rw [← hi]
    exact Nat.nth_monotone hinf (by omega)
  have hp_le_hj : p ≤ n + h ⟨j, by omega⟩ := hle_nth j (by omega)
  -- Find some `k < 29` such that `n + h k ≤ p` and `p < n + h (k + 1)`.
  have hex_k : ∃ k : ℕ, ∃ hk : k < 29, n + h ⟨k, by omega⟩ ≤ p ∧ p < n + h ⟨k + 1, by omega⟩ := by
    -- Induction on `m` (from `j` down? No, just prove: for any `m ≤ 29`, if `p < n + h m` and `n + h 0 ≤ p`,
    -- there exists `k < m` with `n + h k ≤ p < n + h (k + 1)`.)
    have haux : ∀ m : ℕ, (hm : m ≤ 29) → p < n + h ⟨m, by omega⟩ →
        ∃ k : ℕ, ∃ hk : k < m, n + h ⟨k, by omega⟩ ≤ p ∧ p < n + h ⟨k + 1, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _ hlt0
        rw [h0, add_zero] at hlt0
        omega
      | succ m ih =>
        intro hm hltm
        by_cases hle : n + h ⟨m, by omega⟩ ≤ p
        · exact ⟨m, Nat.lt_succ_self m, hle, hltm⟩
        · obtain ⟨k, hk, h1', h2'⟩ := ih (by omega) (by omega)
          exact ⟨k, by omega, h1', h2'⟩
    have hp_lt_next : p < n + h ⟨j + 1, by omega⟩ := by
      have := (hstep j hj).1
      omega
    obtain ⟨k, hk, h1', h2'⟩ := haux (j + 1) (by omega) hp_lt_next
    exact ⟨k, by omega, h1', h2'⟩
  obtain ⟨k, hk, hk_le, hk_lt⟩ := hex_k
  have hq_prime : (n + h ⟨k + 1, by omega⟩).Prime := hprime ⟨k + 1, by omega⟩
  have hq_le_p10 : n + h ⟨k + 1, by omega⟩ ≤ p + 10 := by
    have := (hstep k hk).2
    omega
  have hidx_lt : i + j < Nat.count Nat.Prime (n + h ⟨k + 1, by omega⟩) := by
    have hcount_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, by omega⟩)) =
        n + h ⟨k + 1, by omega⟩ := Nat.nth_count hq_prime
    by_contra hge
    have hle' : Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, by omega⟩)) ≤ p :=
      Nat.nth_monotone hinf (not_lt.mp hge)
    omega
  have hnext_le : Nat.nth Nat.Prime (i + j + 1) ≤ n + h ⟨k + 1, by omega⟩ := by
    calc
      Nat.nth Nat.Prime (i + j + 1)
          ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (n + h ⟨k + 1, by omega⟩)) :=
            Nat.nth_monotone hinf (by omega)
      _ = n + h ⟨k + 1, by omega⟩ := Nat.nth_count hq_prime
  omega
end OMA.R_oeis_a402276_R1
