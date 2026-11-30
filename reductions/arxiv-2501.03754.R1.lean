import OMAStatements.S_arxiv_2501_03754

-- Reduction arxiv-2501.03754.R1 of Do perfect powers repel partition numbers?
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2501_03754_R1

/-- Squares (`p = 2`) repel partition numbers: for every `d : ℕ`, only finitely many `n` have
a square `m^2` within `d` of `p(n)` (with `m ≥ 2`). -/
def H1 : Prop :=
  ∀ d : ℕ,
    {n : ℕ | ∃ m : ℕ, 2 ≤ m ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ 2| ≤ d}.Finite

/-- Odd prime powers (`p` odd prime) repel partition numbers: for every odd prime `p` and `d : ℕ`,
only finitely many `n` have a `p`-th power `m^p` within `d` of `p(n)` (with `m ≥ 2`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ d : ℕ,
    {n : ℕ | ∃ m : ℕ, 2 ≤ m ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ p| ≤ d}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_03754.main := by
  intro h1 h2 k hk d
  -- First show `n ≤ Fintype.card (Nat.Partition n)` for all `n ≥ 1` (or `n ≤ p(n) + 1` for all `n`),
  -- so `{n | p(n) ≤ d + 1}` is finite (handling `m = 0` and `m = 1`).
  have hpart_ge : ∀ n : ℕ, n ≤ Fintype.card (Nat.Partition n) := by
    intro n
    -- Injection `Fin n ↪ Nat.Partition n`? For `n = 0`, `0 ≤ 1`.
    -- For `n ≥ 1` and `j < n`: partition `{j + 1}` plus `n - (j + 1)` copies of `1`!
    -- Its parts multiset is `(j + 1) ::ₘ replicate (n - 1 - j) 1`, which has max element / count of 1s
    -- uniquely determining `j`!
    -- Even simpler: map `j : Fin n` to `parts = (n - j) ::ₘ replicate j 1` (for `j < n`, `n - j ≥ 1`).
    -- Wait: if `j = n - 1`, `n - j = 1`, so `replicate (n - 1) 1` has `n` ones total!
    -- For `j < n - 1`, `n - j ≥ 2`, so count of `1` in `(n - j) ::ₘ replicate j 1` is `j`!
    -- And for `j = n - 1`, count of `1` is `n`, which is `≠ j'` for all `j' < n - 1`!
    -- So `Fin n ↪ Nat.Partition n` is injective!
    have hinj : Function.Injective (fun j : Fin n =>
        ({ parts := (n - j.val) ::ₘ Multiset.replicate j.val 1
           parts_pos := by
             intro x hx
             rw [Multiset.mem_cons] at hx
             rcases hx with rfl | hx
             · omega
             · rw [Multiset.eq_of_mem_replicate hx]; omega
           parts_sum := by
             simp [Multiset.sum_cons, Multiset.sum_replicate] } : Nat.Partition n)) := by
      intro j1 j2 heq
      have hparts : ((n - j1.val) ::ₘ Multiset.replicate j1.val 1) =
          ((n - j2.val) ::ₘ Multiset.replicate j2.val 1) := congrArg Nat.Partition.parts heq
      have hcard := congrArg Multiset.card hparts
      simp at hcard
      exact Fin.ext hcard
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hsmall : {n : ℕ | ∃ m : ℕ, m < 2 ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k| ≤ d}.Finite := by
    apply Set.Finite.subset (Set.finite_le_nat (d + 1))
    intro n ⟨m, hm, hdist⟩
    have hm01 : m = 0 ∨ m = 1 := by omega
    have hp_le : Fintype.card (Nat.Partition n) ≤ d + 1 := by
      rcases hm01 with rfl | rfl
      · simp only [Nat.cast_zero, zero_pow (by omega : k ≠ 0), sub_zero] at hdist
        have : (Fintype.card (Nat.Partition n) : ℤ) ≤ d := le_trans (le_abs_self _) hdist
        omega
      · simp only [Nat.cast_one, one_pow] at hdist
        have : (Fintype.card (Nat.Partition n) : ℤ) - 1 ≤ d := le_trans (le_abs_self _) hdist
        omega
    exact le_trans (hpart_ge n) hp_le
  -- Factor out a prime divisor `p ∣ k` (since `k > 1`), so `m^k = (m^(k/p))^p` with `m^(k/p) ≥ 2` when `m ≥ 2`.
  obtain ⟨p, hp_prime, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hkq⟩ := hpk
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hkq
    omega
  have hbig : {n : ℕ | ∃ m : ℕ, 2 ≤ m ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k| ≤ d}.Finite := by
    have hsub : {n : ℕ | ∃ m : ℕ, 2 ≤ m ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k| ≤ d} ⊆
        {n : ℕ | ∃ m : ℕ, 2 ≤ m ∧ |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ p| ≤ d} := by
      intro n ⟨m, hm2, hdist⟩
      refine ⟨m ^ q, ?_, ?_⟩
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ m ^ 1 := Nat.pow_le_pow_left hm2 1
          _ ≤ m ^ q := Nat.pow_le_pow_right (by omega) hq_pos
      · rw [hkq, mul_comm, pow_mul] at hdist
        simpa [Nat.cast_pow] using hdist
    apply Set.Finite.subset _ hsub
    by_cases hp2 : p = 2
    · subst hp2
      exact h1 d
    · exact h2 p hp_prime (hp_prime.odd_of_ne_two hp2) d
  -- Combine `m < 2` and `2 ≤ m`.
  apply Set.Finite.subset (hsmall.union hbig)
  intro n ⟨m, hdist⟩
  by_cases hm2 : m < 2
  · exact Or.inl ⟨m, hm2, hdist⟩
  · exact Or.inr ⟨m, by omega, hdist⟩
end OMA.R_arxiv_2501_03754_R1
