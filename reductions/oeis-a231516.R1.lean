import OMAStatements.S_oeis_a231516

-- Reduction oeis-a231516.R1 of A231516: Number of ways to write n = x + y with 0 < x <= y such that x!*y + 1 is prime.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the two A231516 conjectures at their verified bound

The conjecture of https://oeis.org/A231516, as formalized in `statements/oeis-a231516.lean`,
is the conjunction of two sentences (Zhi-Wei Sun, Nov 11 2013):

1. every `n > 1` is `x + y` with `0 < x <= y` and `x! * y + 1` prime, and
2. every `n > 3` is `x + y` with `0 < x <= y` and `x! * y - 1` prime.

The entry records a finite verified range for the conjunction: "We have verified the conjecture
for `n` up to `10^6`."

This reduction cuts each sentence exactly at that verified bound: `H1` and `H3` are the finite
verified ranges and `H2` and `H4` are the open tails. `main` performs the two case
distinctions, so nothing is assumed beyond the target's own two sentences cut at the bound;
each hypothesis is a strict sub-case of one sentence.
-/

namespace OMA.R_oeis_a231516_R1

/-- Verified range of the first sentence: every `n` from `2` to `10 ^ 6` is `x + y` with
`0 < x <= y` and `x! * y + 1` prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 1000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x + y = n ∧ Nat.Prime (x.factorial * y + 1)

/-- Open tail of the first sentence: every `n > 10 ^ 6` is `x + y` with `0 < x <= y` and
`x! * y + 1` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 1000000 < n →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x + y = n ∧ Nat.Prime (x.factorial * y + 1)

/-- Verified range of the second sentence: every `n` from `4` to `10 ^ 6` is `x + y` with
`0 < x <= y` and `x! * y - 1` prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 1000000 →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x + y = n ∧ Nat.Prime (x.factorial * y - 1)

/-- Open tail of the second sentence: every `n > 10 ^ 6` is `x + y` with `0 < x <= y` and
`x! * y - 1` prime. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 < n → 1000000 < n →
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x + y = n ∧ Nat.Prime (x.factorial * y - 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a231516.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 1000000
    · exact h1 n hn h
    · exact h2 n hn (by omega)
  · intro n hn
    by_cases h : n ≤ 1000000
    · exact h3 n hn h
    · exact h4 n hn (by omega)

end OMA.R_oeis_a231516_R1
