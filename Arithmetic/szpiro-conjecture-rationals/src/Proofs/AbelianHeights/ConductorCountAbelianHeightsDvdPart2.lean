module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

private theorem abelian_heights_dvd_lem_30 {R : Type*} [CommMonoid R] {π x y : R} {i j k : ℕ}
    (hk : k ≤ i + j) (hx : π ^ i ∣ x) (hy : π ^ j ∣ y) : π ^ k ∣ x * y :=
  (pow_dvd_pow π hk).trans (pow_add π i j ▸ mul_dvd_mul hx hy)

private theorem abelian_heights_dvd_lem_94 {R : Type*} [CommMonoid R] {π x : R} {i k : ℕ} (m : ℕ)
    (hk : k ≤ i * m) (hx : π ^ i ∣ x) : π ^ k ∣ x ^ m :=
  (pow_dvd_pow π hk).trans (pow_mul π i m ▸ pow_dvd_pow_of_dvd hx m)

private theorem abelian_heights_dvd_of_prime_lem_24 {R : Type*} [CommRing R] [IsDomain R]
    {π x y : R} (hπ : Prime π) {j : ℕ} (hx : ¬ π ∣ x) (hy : π ^ (j + 1) ∣ y) :
    ¬ π ^ (j + 1) ∣ π ^ j * x ^ 2 - y := by
  intro h
  have h' : π ^ j * π ∣ π ^ j * x ^ 2 := by simpa [← pow_succ] using dvd_add h hy
  exact hx (hπ.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero j hπ.ne_zero)).1 h'))

private theorem norm_dvd_of_prime_lem {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) : ¬ (p : ℤ_[p]) ∣ 4 := by
  intro h
  have h4 : ‖((4 : ℕ) : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 <|
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h' =>
      h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow (n := 2) h'))
  have h1 := (PadicInt.norm_lt_one_iff_dvd _).2 h
  push_cast at h4
  linarith

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n : ℕ}

private theorem abelian_heights_dvd_lem_148 (h : HasStarOrders W n) :
    (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ := by
  obtain ⟨⟨h₁, -, h₃, h₄, -⟩, -⟩ := h
  rw [b₄]
  exact dvd_add (dvd_mul_of_dvd_right h₄ _) (abelian_heights_dvd_lem_30 (by omega) h₁ h₃)

private theorem abelian_heights_dvd_lem_98 (h : HasStarOrders W n) (hn : 1 ≤ n) :
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ := by
  have h_ne_zero_hyp_388 := abelian_heights_dvd_lem_148 h
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ := by
    rw [b₂]
    exact dvd_add (abelian_heights_dvd_lem_94 2 (by omega) h₁) (dvd_mul_of_dvd_right h₂ _)
  have h_eq_hyp_7738 : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆]
    exact dvd_add (abelian_heights_dvd_lem_94 2 (by omega) h₃) (dvd_mul_of_dvd_right h₆ _)
  have h_eq_hyp_9462 : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ := by
    rw [b₈]
    refine dvd_sub (dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_) (abelian_heights_dvd_lem_94 2 (by omega) h₄)
    · exact abelian_heights_dvd_lem_30 (by omega) (abelian_heights_dvd_lem_94 2 le_rfl h₁) h₆
    · exact abelian_heights_dvd_lem_30 (by omega) (dvd_mul_of_dvd_right h₂ _) h₆
    · exact abelian_heights_dvd_lem_30 (by omega) (abelian_heights_dvd_lem_30 le_rfl h₁ h₃) h₄
    · exact abelian_heights_dvd_lem_30 (by omega) h₂ (abelian_heights_dvd_lem_94 2 le_rfl h₃)
  rw [Δ]
  refine dvd_add (dvd_sub (dvd_sub ?_ ?_) ?_) ?_
  · exact abelian_heights_dvd_lem_30 (by omega) (dvd_neg.2 (abelian_heights_dvd_lem_94 2 le_rfl hb₂)) h_eq_hyp_9462
  · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_94 3 (by omega) h_ne_zero_hyp_388) _
  · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_94 2 (by omega) h_eq_hyp_7738) _
  · exact abelian_heights_dvd_lem_30 (by omega)
      (abelian_heights_dvd_lem_30 le_rfl (dvd_mul_of_dvd_right hb₂ _) h_ne_zero_hyp_388) h_eq_hyp_7738

private theorem abelian_heights_dvd_lem_190 {W : WeierstrassCurve ℤ_[2]}
    (h : HasStarOrders W n) (hn : 1 ≤ n) : ¬ ((2 : ℕ) : ℤ_[2]) ^ 7 ∣ W.c₄ := by
  have hπ : ((2 : ℕ) : ℤ_[2]) = 2 := Nat.cast_ofNat
  have hprime : Prime ((2 : ℕ) : ℤ_[2]) := PadicInt.prime_p
  have h_ne_zero_hyp_388 : ((2 : ℕ) : ℤ_[2]) ^ 3 ∣ W.b₄ :=
    (pow_dvd_pow _ (by omega)).trans (abelian_heights_dvd_lem_148 h)
  obtain ⟨⟨h₁, h₂, h₃, h₄, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ ((2 : ℕ) : ℤ_[2]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  by_cases ha₂ : ((2 : ℕ) : ℤ_[2]) ∣ a
  · obtain ⟨a', rfl⟩ := ha₂
    obtain ⟨u, hu⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans h₄
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (pow_dvd_pow _ (by omega : 2 ≤ (n + 4) / 2)).trans h₃
    have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 6 * (((2 : ℕ) : ℤ_[2]) * a' ^ 2 + b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    have h_le_hyp_12202 : ((2 : ℕ) : ℤ_[2]) ^ (6 + 1) ∣ 24 * W.b₄ :=
      ⟨3 * (u + a' * v), by rw [b₄, hu, core_arithmetic_eq_lem_15176, ha, hπ]; ring⟩
    rw [hc₄]
    refine abelian_heights_dvd_of_prime_lem_24 hprime (fun hc => hb' ?_) h_le_hyp_12202
    exact (dvd_add_right (dvd_mul_right _ (a' ^ 2))).1 hc
  · have hc₄ : W.c₄ = ((2 : ℕ) : ℤ_[2]) ^ 4 * (a ^ 2 + ((2 : ℕ) : ℤ_[2]) * b) ^ 2 -
        24 * W.b₄ := by
      rw [c₄, b₂, ha, hb, hπ]
      ring
    obtain ⟨t, ht⟩ := h_ne_zero_hyp_388
    have h_le_hyp_12202 : ((2 : ℕ) : ℤ_[2]) ^ (4 + 1) ∣ 24 * W.b₄ := ⟨6 * t, by rw [ht, hπ]; ring⟩
    refine mt ((pow_dvd_pow _ (by norm_num : 4 + 1 ≤ 7)).trans ·) ?_
    rw [hc₄]
    refine abelian_heights_dvd_of_prime_lem_24 hprime (fun hc => ha₂ ?_) h_le_hyp_12202
    exact hprime.dvd_of_dvd_pow (n := 2) ((dvd_add_left (dvd_mul_right _ b)).1 hc)

private theorem abelian_heights_dvd_lem_54 (h : HasStarOrders W n) (hn : 1 ≤ n)
    (hp : p ≠ 2) : ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄ := by
  have hprime : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨t, ht⟩ := (pow_dvd_pow _ (by omega : 3 ≤ (n + 5) / 2)).trans
    (abelian_heights_dvd_lem_148 h)
  obtain ⟨⟨h₁, h₂, -, -, -⟩, h₂'⟩ := h
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hb' : ¬ (p : ℤ_[p]) ∣ b := by
    rintro ⟨d, rfl⟩
    exact h₂' ⟨d, by rw [hb]; ring⟩
  have hc₄ : W.c₄ = (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) * a ^ 2 + 4 * b) ^ 2 - 24 * W.b₄ := by
    rw [c₄, b₂, ha, hb]
    ring
  rw [hc₄]
  refine abelian_heights_dvd_of_prime_lem_24 hprime (fun hc => ?_) ⟨24 * t, by rw [ht]; ring⟩
  have h_step_hyp_2602 : (p : ℤ_[p]) ∣ 4 * b := (dvd_add_right (dvd_mul_right _ (a ^ 2))).1 hc
  exact (hprime.dvd_or_dvd h_step_hyp_2602).elim (norm_dvd_of_prime_lem hp) hb'

theorem abs_le_lem_920 : IsPrimeNePred10 := by
  intro p _ W n hn h
  refine ⟨abelian_heights_dvd_lem_98 h hn, ?_, abelian_heights_dvd_lem_54 h hn⟩
  rcases eq_or_ne p 2 with rfl | hp
  · exact abelian_heights_dvd_lem_190 h hn
  · exact mt ((pow_dvd_pow _ (by norm_num : 3 ≤ 7)).trans ·)
      (abelian_heights_dvd_lem_54 h hn hp)

end Corollaries.ConductorCount
