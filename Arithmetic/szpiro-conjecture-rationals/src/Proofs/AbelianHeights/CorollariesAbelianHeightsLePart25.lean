module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section h_step_hyp_29752

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma abelian_heights_le_lem_292 (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma abelian_heights_dvd_lem_114 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (abelian_heights_le_lem_292 hx hy)

private lemma abelian_heights_dvd_lem_10 (hx : ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    ¬ q ^ (m + 1) ∣ x + y :=
  fun h ↦ hx (by simpa using dvd_sub h hy)

variable [IsDomain R]

private lemma prime_iff_lem_14 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma abelian_heights_dvd_of_prime_lem_2 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, core_arithmetic_eq_lem_15176⟩ := hy
  rw [prime_iff_lem_14 hq] at hu core_arithmetic_eq_lem_15176
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    prime_iff_lem_14 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu core_arithmetic_eq_lem_15176⟩

end h_step_hyp_29752

private lemma abelian_heights_dvd_of_prime_lem {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}
    (hW : HasCoefficientOrders W 1 1 2 2 3) : (p : ℤ_[p]) ^ 7 ∣ W.Δ - 16 * cubicDisc W := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩, ⟨x₆, h₆⟩⟩ := hW
  set q : ℤ_[p] := (p : ℤ_[p])
  refine ⟨-x₁ ^ 6 * x₆ * q ^ 2 + x₁ ^ 5 * x₃ * x₄ * q ^ 2 - x₁ ^ 4 * x₂ * x₃ ^ 2 * q ^ 2 -
    12 * x₁ ^ 4 * x₂ * x₆ * q + x₁ ^ 4 * x₄ ^ 2 * q + 8 * x₁ ^ 3 * x₂ * x₃ * x₄ * q +
    x₁ ^ 3 * x₃ ^ 3 * q ^ 2 + 36 * x₁ ^ 3 * x₃ * x₆ * q - 8 * x₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2 * q -
    48 * x₁ ^ 2 * x₂ ^ 2 * x₆ + 8 * x₁ ^ 2 * x₂ * x₄ ^ 2 - 30 * x₁ ^ 2 * x₃ ^ 2 * x₄ * q +
    72 * x₁ ^ 2 * x₄ * x₆ + 16 * x₁ * x₂ ^ 2 * x₃ * x₄ + 36 * x₁ * x₂ * x₃ ^ 3 * q +
    144 * x₁ * x₂ * x₃ * x₆ - 96 * x₁ * x₃ * x₄ ^ 2 - 16 * x₂ ^ 3 * x₃ ^ 2 +
    72 * x₂ * x₃ ^ 2 * x₄ - 27 * x₃ ^ 4 * q - 216 * x₃ ^ 2 * x₆, ?_⟩
  simp only [Δ, b₂, b₄, b₆, b₈, cubicDisc, h₁, h₂, h₃, h₄, h₆]
  ring

private lemma prime_dvd_lem_6 : Prime ((3 : ℕ) : ℤ_[3]) ∧ ¬ ((3 : ℕ) : ℤ_[3]) ∣ 4 ∧
    ¬ ((3 : ℕ) : ℤ_[3]) ∣ 16 := by
  have hq : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p
  refine ⟨hq, fun h ↦ hq.not_dvd_one ?_, fun h ↦ hq.not_dvd_one ?_⟩
  · rw [show (4 : ℤ_[3]) = (3 : ℕ) * 1 + 1 by norm_num] at h
    exact (dvd_add_right (dvd_mul_right _ _)).1 h
  · rw [show (16 : ℤ_[3]) = (3 : ℕ) * 5 + 1 by norm_num] at h
    exact (dvd_add_right (dvd_mul_right _ _)).1 h

theorem abelian_heights_eq_lem_1348 : IsWittSubspaceEqPred120 := by
  intro h_eq_hyp_462 n W hW h
  obtain ⟨hq, h4, h_norm_lt_hyp_22⟩ := prime_dvd_lem_6
  rcases n with _ | n
  · obtain ⟨hc, hd⟩ := hW
    refine hd (hq.pow_dvd_of_dvd_mul_left 7 h_norm_lt_hyp_22 ?_)
    simpa using dvd_sub ((pow_dvd_pow _ (by omega)).trans h) (abelian_heights_dvd_of_prime_lem hc)
  obtain ⟨⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂'⟩, h_eq_hyp_1274⟩ := hW
  obtain ⟨h_dvd_hyp_98, h_eq_hyp_8048⟩ := h_eq_hyp_462 3 W (n + 1) (by omega) ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂'⟩ h_eq_hyp_1274
  set q : ℤ_[3] := ((3 : ℕ) : ℤ_[3])
  have hb2 : q ^ 1 ∣ W.b₂ ∧ ¬ q ^ (1 + 1) ∣ W.b₂ := by
    rw [b₂, sq]
    refine ⟨dvd_add (dvd_mul_of_dvd_left h₁ W.a₁) (dvd_mul_of_dvd_right h₂ 4),
      fun h ↦ h₂' (hq.pow_dvd_of_dvd_mul_left 2 h4 ?_)⟩
    simpa using dvd_sub h (abelian_heights_le_lem_292 h₁ h₁)
  have h_step_hyp_38566 : q ^ ((n + 6) / 2) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h₄ 2) (abelian_heights_dvd_lem_114 (by omega) h₁ h₃)
  have h_step_hyp_34224 : q ^ (n + 4) ∣ W.b₆ := by
    rw [b₆, sq]
    exact dvd_add (abelian_heights_dvd_lem_114 (by omega) h₃ h₃) (dvd_mul_of_dvd_right h₆ 4)
  have h_eq_hyp_1326 := abelian_heights_dvd_of_prime_lem_2 hq (abelian_heights_dvd_of_prime_lem_2 hq hb2 hb2) ⟨h_dvd_hyp_98, h_eq_hyp_8048⟩
  rw [show 1 + 1 + (n + 1 + 4) = n + 7 by omega] at h_eq_hyp_1326
  have hΔ : ¬ q ^ (n + 7 + 1) ∣ W.Δ := by
    rw [show W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
        (9 * (W.b₂ * W.b₄ * W.b₆) - 8 * (W.b₄ * (W.b₄ * W.b₄)) - 27 * (W.b₆ * W.b₆)) by
      rw [Δ]; ring]
    refine abelian_heights_dvd_lem_10 (by rw [dvd_neg]; exact h_eq_hyp_1326.2) (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) (abelian_heights_le_lem_292 hb2.1 h_step_hyp_38566) h_step_hyp_34224) 9
    · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) h_step_hyp_38566 (abelian_heights_le_lem_292 h_step_hyp_38566 h_step_hyp_38566)) 8
    · exact dvd_mul_of_dvd_right (abelian_heights_dvd_lem_114 (by omega) h_step_hyp_34224 h_step_hyp_34224) 27
  exact hΔ ((pow_dvd_pow _ (by omega)).trans h)

end Corollaries
