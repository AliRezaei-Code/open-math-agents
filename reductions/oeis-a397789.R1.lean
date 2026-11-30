import OMAStatements.S_oeis_a397789

-- Reduction oeis-a397789.R1 of A397789: a(n) = nearest prime to prime(n)^(3/2).
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a397789_R1

/-- Small half-gap regime (`h < 3163`, where `m = (p₁ + p₂) / 2` and `h = (p₂ - p₁) / 2`):
for consecutive odd primes `p₁ = m - h < p₂ = m + h` with `2 ≤ h < 3163`, no odd prime `q`
satisfies `m^2 < q^3 < m^2 + h^2`. -/
def H1 : Prop :=
  ∀ m h q : ℕ, 2 ≤ h → h < 3163 → h < m →
    (m - h).Prime → (m + h).Prime → (∀ p : ℕ, p.Prime → m - h < p → p < m + h → False) →
    q.Prime → Odd q → ¬ (m ^ 2 < q ^ 3 ∧ q ^ 3 < m ^ 2 + h ^ 2)

/-- Large half-gap regime (`h ≥ 3163`): for consecutive odd primes `p₁ = m - h < p₂ = m + h`
with `3163 ≤ h`, no odd prime `q` satisfies `m^2 < q^3 < m^2 + h^2`. -/
def H2 : Prop :=
  ∀ m h q : ℕ, 3163 ≤ h → h < m →
    (m - h).Prime → (m + h).Prime → (∀ p : ℕ, p.Prime → m - h < p → p < m + h → False) →
    q.Prime → Odd q → ¬ (m ^ 2 < q ^ 3 ∧ q ^ 3 < m ^ 2 + h ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397789.main := by
  intro h1 h2 p₁ p₂ q hp₁ hp₂ hq hlt hcons hband
  rcases hband with ⟨hlow, hhigh⟩
  -- Case p₁ = 2: consecutive prime is p₂ = 3, and (2 + 3)^2 = 25 < 4*q^3 < 2*(4 + 9) = 26 is impossible.
  have hp₁_ne2 : p₁ ≠ 2 := by
    intro h2eq
    subst h2eq
    have hp₂_eq3 : p₂ = 3 := by
      by_contra hne3
      have hp₂_gt3 : 3 < p₂ := by omega
      exact hcons ⟨3, by decide, by omega, hp₂_gt3⟩
    subst hp₂_eq3
    omega
  have hp₁_odd : Odd p₁ := hp₁.odd_of_ne_two hp₁_ne2
  have hp₂_odd : Odd p₂ := hp₂.odd_of_ne_two (by have := hp₁.two_le; omega)
  -- Write p₁ = m - h and p₂ = m + h with m = (p₁ + p₂) / 2 and h = (p₂ - p₁) / 2.
  set m := (p₁ + p₂) / 2
  set h := (p₂ - p₁) / 2
  have hsum : p₁ + p₂ = 2 * m := by
    rcases hp₁_odd with ⟨a, ha⟩
    rcases hp₂_odd with ⟨b, hb⟩
    omega
  have hdiff : p₂ - p₁ = 2 * h := by
    rcases hp₁_odd with ⟨a, ha⟩
    rcases hp₂_odd with ⟨b, hb⟩
    omega
  have hm_sub : m - h = p₁ := by omega
  have hm_add : m + h = p₂ := by omega
  have hhm : h < m := by have := hp₁.two_le; omega
  have h_pos : 1 ≤ h := by omega
  -- Translate (p₁ + p₂)^2 < 4*q^3 and 2*q^3 < p₁^2 + p₂^2 into m^2 < q^3 < m^2 + h^2.
  have hmq_low : m ^ 2 < q ^ 3 := by nlinarith
  have hmq_high : q ^ 3 < m ^ 2 + h ^ 2 := by
    have hid : p₁ ^ 2 + p₂ ^ 2 = 2 * (m ^ 2 + h ^ 2) := by
      have h1' : (p₁ : ℤ) + (p₂ : ℤ) = 2 * (m : ℤ) := by omega
      have h2' : (p₂ : ℤ) - (p₁ : ℤ) = 2 * (h : ℤ) := by omega
      have hsq : ((p₁ : ℤ) ^ 2 + (p₂ : ℤ) ^ 2) = 2 * ((m : ℤ) ^ 2 + (h : ℤ) ^ 2) := by
        nlinarith
      exact_mod_cast hsq
    omega
  -- Twin primes (h = 1) are immediately excluded since m^2 < q^3 < m^2 + 1 is impossible.
  have hh2 : 2 ≤ h := by
    by_contra hlt2
    have hh1 : h = 1 := by omega
    rw [hh1] at hmq_high
    omega
  -- Exclude q = 2: m ≥ p₁ + 1 ≥ 4 so q^3 = 8 < 16 ≤ m^2.
  have hq_odd : Odd q := by
    apply hq.odd_of_ne_two
    intro hq2
    subst hq2
    have hm3 : 3 ≤ m := by have := hp₁.two_le; omega
    nlinarith
  have hcons' : ∀ p : ℕ, p.Prime → m - h < p → p < m + h → False := by
    intro p hp h1' h2'
    rw [hm_sub] at h1'
    rw [hm_add] at h2'
    exact hcons ⟨p, hp, h1', h2'⟩
  by_cases hsmall : h < 3163
  · exact h1 m h q hh2 hsmall hhm (hm_sub ▸ hp₁) (hm_add ▸ hp₂) hcons' hq hq_odd ⟨hmq_low, hmq_high⟩
  · exact h2 m h q (by omega) hhm (hm_sub ▸ hp₁) (hm_add ▸ hp₂) hcons' hq hq_odd ⟨hmq_low, hmq_high⟩
end OMA.R_oeis_a397789_R1
