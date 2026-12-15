module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2412

theorem sqrt_le_lem_94 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ArtinGaloisNs846.x ^ a ≤ R.Z ∧
      ArtinGaloisNs846.x ^ (-A) * Real.sqrt ArtinGaloisNs846.N + ArtinGaloisNs846.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨1, fun ArtinGaloisNs846 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := hx
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have hA := R.ideal_prime_card_le_lem_2
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
  have hP0 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_step_hyp_59316 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.card_le_fld_14
    nlinarith
  have IsConvexMeasureExistsPred82 := R.prop_fld_1142
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans h_step_hyp_59316, ?_⟩
  have hN : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.I := by
    have h1 : (Finset.univ : Finset (Fin ArtinGaloisNs846.N)).card =
        ∑ b : Fin ArtinGaloisNs846.I, (Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin ArtinGaloisNs846.I, ((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℝ)
        ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.x := Finset.sum_le_sum fun b _ => ArtinGaloisNs846.card_le_fld_10 b
      _ = ArtinGaloisNs846.x * ArtinGaloisNs846.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt ArtinGaloisNs846.N ≤ Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) with hs
  set t := Real.sqrt (ArtinGaloisNs846.N : ℝ) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_ne_hyp_304 : t * t = ArtinGaloisNs846.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : ArtinGaloisNs846.x ^ (-A) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : ArtinGaloisNs846.x ^ (-A) * t ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN matrix_linear_exists_lem_1318 hxm
  have hT' := R.sc'.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < R.sc'.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ R.sc'.T := by linarith
  have h_card_hyp_30 : convexMeasureDef_830 ≠ 0 := by
    rintro rfl
    rw [R.prop_fld_284, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.prop_fld_284]
    exact le_self_pow₀ (by linarith) h_card_hyp_30
  have h_lt_hyp_530 : 0 < R.Z := by linarith
  have h_lt_hyp_158 : 0 < R.Z ^ 2 := pow_pos h_lt_hyp_530 2
  have h_ideal_eq_hyp_18 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos h_lt_hyp_1728 _) h_lt_hyp_158]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 R.prop_fld_838
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ h_lt_hyp_530.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos h_lt_hyp_1728 _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.matrixDef_284 := by rw [one_mul]; exact h4
  have h_step_hyp_62530 := ArtinGaloisNs846.exp_le_lem_612
  have h_le_hyp_10774 : 1 ≤ ArtinGaloisNs846.x ^ a := Real.one_le_rpow hx1 ha
  have val_iff_lem_104 : t ≤ 2 * ArtinGaloisNs846.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have h_eq_hyp_322 : 2 * ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : ArtinGaloisNs846.x ^ (-12 : ℝ) * ArtinGaloisNs846.x ^ (4 * (a + 30)) = ArtinGaloisNs846.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * ArtinGaloisNs846.x ^ a ≤ 100 * ArtinGaloisNs846.x ^ (4 * (a + 30) - 12) := by linarith
      _ = ArtinGaloisNs846.x ^ (-12 : ℝ) * (100 * ArtinGaloisNs846.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (ArtinGaloisNs846.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * s := by
    calc (ArtinGaloisNs846.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ ArtinGaloisNs846.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left h_ideal_eq_hyp_18 (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [h_ne_hyp_304]; ring
      _ ≤ s * (ArtinGaloisNs846.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (val_iff_lem_104.trans h_eq_hyp_322) matrix_linear_exists_lem_1318 hs0) h_lt_hyp_158.le
      _ = ArtinGaloisNs846.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ h_lt_hyp_158.ne']; ring
  linarith

end ArtinGaloisNs2412

end ArtinDedekindLSeries
