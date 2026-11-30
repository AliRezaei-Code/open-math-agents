import OMAStatements.S_oeis_a091689

-- Reduction oeis-a091689.R1 of A091689: Smallest partition number with n-th prime as factor.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a091689_R1

/-- Primes `p ≡ 1 (mod 6)` with `p ≥ 5` divide some partition number `p(n)`
(follows from Ono's 2000 theorem on Ramanujan-type congruences for every prime `≥ 5`). -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p % 6 = 1 →
    ∃ n : ℕ, p ∣ Fintype.card (Nat.Partition n)

/-- Primes `p ≡ 5 (mod 6)` with `p ≥ 5` divide some partition number `p(n)`
(follows from Ono's 2000 theorem on Ramanujan-type congruences for every prime `≥ 5`). -/
def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → p % 6 = 5 →
    ∃ n : ℕ, p ∣ Fintype.card (Nat.Partition n)
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091689.main := by
  intro h1 h2 p hp
  -- Helper to compute Fintype.card (Nat.Partition n) for small n via explicit Finset enumeration.
  have card_part_eq : ∀ (n : ℕ) (S : Finset (Multiset ℕ)),
      (∀ P : Nat.Partition n, P.parts ∈ S) →
      (∀ s ∈ S, (∀ x ∈ s, 0 < x) ∧ s.sum = n) →
      Fintype.card (Nat.Partition n) = S.card := by
    intro n S hmem hvalid
    have heq : (Finset.univ : Finset (Nat.Partition n)).image Nat.Partition.parts = S := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨P, rfl⟩
        exact hmem P
      · intro hs
        obtain ⟨hpos, hsum⟩ := hvalid s hs
        exact ⟨⟨s, fun hx => hpos _ hx, hsum⟩, rfl⟩
    have hinj : Function.Injective (Nat.Partition.parts : Nat.Partition n → Multiset ℕ) := by
      intro P Q h
      cases P; cases Q; simp_all
    rw [← heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hzero : ∀ u : Multiset ℕ, (∀ x ∈ u, 0 < x) → u.sum = 0 → u = 0 := by
    intro u hu hsu
    by_contra hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have := hu c hc; have := Multiset.le_sum_of_mem hc; omega
  have hone : ∀ u : Multiset ℕ, (∀ x ∈ u, 0 < x) → u.sum = 1 → u = {1} := by
    intro u hu hsu
    induction u using Multiset.induction with
    | empty => simp at hsu
    | cons a v _ =>
      simp only [Multiset.sum_cons] at hsu
      have ha := hu a (Multiset.mem_cons_self a v)
      have ha1 : a = 1 := by omega
      subst ha1
      have hv := hzero v (fun x hx => hu x (Multiset.mem_cons_of_mem hx)) (by omega)
      subst hv; rfl
  have htwo : ∀ u : Multiset ℕ, (∀ x ∈ u, 0 < x) → u.sum = 2 → u = {2} ∨ u = {1, 1} := by
    intro u hu hsu
    induction u using Multiset.induction with
    | empty => simp at hsu
    | cons a v _ =>
      simp only [Multiset.sum_cons] at hsu
      have ha := hu a (Multiset.mem_cons_self a v)
      have ha12 : a = 1 ∨ a = 2 := by omega
      rcases ha12 with rfl | rfl
      · right; rw [hone v (fun x hx => hu x (Multiset.mem_cons_of_mem hx)) (by omega)]; rfl
      · left; rw [hzero v (fun x hx => hu x (Multiset.mem_cons_of_mem hx)) (by omega)]; rfl
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := card_part_eq 2 {{2}, {1, 1}}
      (by
        intro ⟨s, hpos, hsum⟩
        rcases htwo s (fun x hx => hpos hx) hsum with rfl | rfl <;> simp)
      (by decide)
    rw [h]; decide
  have hp3 : Fintype.card (Nat.Partition 3) = 3 := by
    have h := card_part_eq 3 {{3}, {2, 1}, {1, 1, 1}}
      (by
        intro ⟨s, hpos, hsum⟩
        dsimp only
        have hpos' : ∀ x ∈ s, 0 < x := fun x hx => hpos hx
        clear hpos
        induction s using Multiset.induction with
        | empty => simp at hsum
        | cons a t _ =>
          simp only [Multiset.sum_cons] at hsum
          have ha := hpos' a (Multiset.mem_cons_self a t)
          have ha123 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
          rcases ha123 with rfl | rfl | rfl
          · rcases htwo t (fun x hx => hpos' x (Multiset.mem_cons_of_mem hx)) (by omega) with rfl | rfl
            · decide
            · simp
          · rw [hone t (fun x hx => hpos' x (Multiset.mem_cons_of_mem hx)) (by omega)]; simp
          · rw [hzero t (fun x hx => hpos' x (Multiset.mem_cons_of_mem hx)) (by omega)]; simp)
      (by decide)
    rw [h]; decide
  -- Handle p = 2, 3 directly via p(2) = 2 and p(3) = 3; for p ≥ 5 split by p % 6 ∈ {1, 5}.
  by_cases hp2_eq : p = 2
  · subst hp2_eq; exact ⟨2, by rw [hp2]⟩
  · by_cases hp3_eq : p = 3
    · subst hp3_eq; exact ⟨3, by rw [hp3]⟩
    · have hp5 : 5 ≤ p := by
        have hge2 : 2 ≤ p := hp.two_le
        have hne4 : p ≠ 4 := by intro h; subst h; norm_num at hp
        omega
      have hnot2 : ¬ 2 ∣ p := by
        intro h2p
        rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega
      have hnot3 : ¬ 3 ∣ p := by
        intro h3p
        rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h <;> omega
      have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
      rcases hmod6 with h6_1 | h6_5
      · exact h1 p hp hp5 h6_1
      · exact h2 p hp hp5 h6_5
end OMA.R_oeis_a091689_R1
