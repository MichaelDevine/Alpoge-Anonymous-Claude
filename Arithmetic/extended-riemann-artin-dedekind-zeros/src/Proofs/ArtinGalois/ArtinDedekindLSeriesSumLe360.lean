module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogPrimeSumPart2
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogLeExp

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs1672.sum_le_lem_360 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p ≤ ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 2 := by
  intro β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := log_exp_le_lem_134 (2 * k * (1 + k))
  refine ⟨x₁, fun ArtinGaloisNs846 R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ ArtinGaloisNs846.x hx
  have hx0 : 0 < ArtinGaloisNs846.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ ArtinGaloisNs846.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have val_fld_1682 : 1 ≤ Real.log ArtinGaloisNs846.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have infPlaceFinPlaceDiscrDef : 0 ≤ ArtinGaloisNs846.h := le_trans (pow_nonneg (by linarith [R.prop_fld_1142]) _) R.prop_fld_1728
  have ha₀ : 0 ≤ ArtinGaloisNs846.a₀ := mul_nonneg infPlaceFinPlaceDiscrDef hx0.le
  have hsum : ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p =
      ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p =
        ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * (fun n : ℕ => (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / n) P :=
            R.log_prime_sum_lt_lem (fun n : ℕ => (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have h_le_hyp_8398 : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.prime_fld_4.pos
  have hS := log_prime_sum_le_lem_2 (R.q₀ ^ 2) K₀ h_le_hyp_8398
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_log_ne_zero_hyp : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log ArtinGaloisNs846.x := by
    have h_norm_lt_hyp_98 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log ArtinGaloisNs846.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ G := by rw [hG]; exact R.prop_fld_2394
      calc Real.log R.q₀ ≤ Real.log (2 * ArtinGaloisNs846.x ^ G) := Real.log_le_log h_norm_lt_hyp_98 hle
        _ = Real.log 2 + G * Real.log ArtinGaloisNs846.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log ArtinGaloisNs846.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log ArtinGaloisNs846.x ≤ |G| * Real.log ArtinGaloisNs846.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log ArtinGaloisNs846.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have h_log_le_hyp_490 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_le_hyp_13786 : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log ArtinGaloisNs846.x ^ 2 := by
    have h_ne_zero_hyp_1362 : 0 ≤ k * Real.log ArtinGaloisNs846.x := mul_nonneg core_arithmetic_exists_lem_758 (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log ArtinGaloisNs846.x) * (1 + k * Real.log ArtinGaloisNs846.x) :=
          mul_le_mul h_log_ne_zero_hyp (by linarith) (by linarith) h_ne_zero_hyp_1362
      _ ≤ k * (1 + k) * Real.log ArtinGaloisNs846.x ^ 2 := by
          have t : k * Real.log ArtinGaloisNs846.x ≤ k * Real.log ArtinGaloisNs846.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) core_arithmetic_exists_lem_758
          nlinarith
  have matrix_linear_iff_lem_194 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ 2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by
    have h0 : 0 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by positivity
    have h1 : 1 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ val_fld_1682)
    have := Nat.ceil_lt_add_one h0
    unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106
    linarith
  calc ∑ p ∈ R.combinatorics_graph_prop_lem_72, ArtinGaloisNs846.w.galoisLogCardDef p * ArtinGaloisNs846.card_le_lem_296 p
      = ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * ArtinGaloisNs846.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 * ArtinGaloisNs846.a₀) * (k * (1 + k) * Real.log ArtinGaloisNs846.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right matrix_linear_iff_lem_194 ha₀) h_le_hyp_13786 hS0
          (mul_nonneg (by positivity) ha₀)
    _ = ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x * (2 * k * (1 + k) * Real.log ArtinGaloisNs846.x ^ 4) := by ring
    _ ≤ ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 2 := by ring

theorem ArtinGaloisNs1672.log_sqrt_le_lem_4 :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      C * ArtinGaloisNs846.w.artinGaloisDef_1328 * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp +
          ArtinGaloisNs846.a₀ * ArtinGaloisNs846.x ^ 5 * Real.sqrt ArtinGaloisNs846.I) / (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹) ^ 2 + 10 ≤ ArtinGaloisNs846.h := by
  intro C β₀ A a K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B
  refine ⟨6000 * |C| + 2, fun ArtinGaloisNs846 R hx => ?_⟩
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have h_dvd_hyp_70 : 1 ≤ 4 * (a + 30) := by linarith [R.prop_fld_306]
  have polynomial_rings_eq_lem_774 : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
  have h_lin_indep_hyp_70 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) polynomial_rings_eq_lem_774) R.card_le_fld_14
  have h_step_hyp_54742 : ArtinGaloisNs846.x ≤ R.Z := by
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 h_dvd_hyp_70
      _ ≤ R.Z := h_lin_indep_hyp_70
  have h_eq_hyp_8466 : 6000 * |C| + 2 ≤ R.Z := le_trans hx h_step_hyp_54742
  have h_ne_zero_hyp_2022 : 0 ≤ matrixLinearDef_20 R.prop_fld_288 R.supp := by
    unfold matrixLinearDef_20
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.prop_fld_288 p).artin_galois_le_lem_98
  have val_fld_588 : 1 ≤ R.Z := by linarith [R.prop_fld_1142]
  have prop_fld_2202 : |ArtinGaloisNs846.w.artinGaloisDef_1328| ≤ R.Z := by
    rcases le_or_gt |ArtinGaloisNs846.w.artinGaloisDef_1328| 1 with h | h
    · linarith
    · calc |ArtinGaloisNs846.w.artinGaloisDef_1328| = |ArtinGaloisNs846.w.artinGaloisDef_1328| ^ 1 := (pow_one _).symm
        _ ≤ |ArtinGaloisNs846.w.artinGaloisDef_1328| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.artin_galois_le_lem_1856
  have hh : R.Z ^ (10 * primitiveElementConstant + 100) ≤ ArtinGaloisNs846.h :=
    le_trans (pow_le_pow_right₀ val_fld_588 (by omega)) R.prop_fld_1728
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_step_hyp_59778 : Real.sqrt ArtinGaloisNs846.I ≤ ArtinGaloisNs846.I := by
    calc Real.sqrt ArtinGaloisNs846.I ≤ Real.sqrt ((ArtinGaloisNs846.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ArtinGaloisNs846.I := Real.sqrt_sq (by linarith)
  have core_arithmetic_eq_lem_15176 : ArtinGaloisNs846.x ^ 6 * Real.sqrt ArtinGaloisNs846.I ≤ R.Z := by
    calc ArtinGaloisNs846.x ^ 6 * Real.sqrt ArtinGaloisNs846.I ≤ ArtinGaloisNs846.x ^ 6 * ArtinGaloisNs846.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans h_step_hyp_59778 ArtinGaloisNs846.matrix_linear_mem_lem_1192) (by positivity)
      _ = ArtinGaloisNs846.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
      _ ≤ R.Z := h_lin_indep_hyp_70
  exact log_le_of_exp_abs_lem C R.Z ArtinGaloisNs846.h (matrixLinearDef_20 R.prop_fld_288 R.supp) ArtinGaloisNs846.x (Real.sqrt ArtinGaloisNs846.I) ArtinGaloisNs846.w.artinGaloisDef_1328 primitiveElementConstant R.prop_fld_1142 h_eq_hyp_8466 hx1 h_step_hyp_54742
    h_ne_zero_hyp_2022 R.combinatorics_graph_le_lem_242 prop_fld_2202 hh (Real.sqrt_nonneg _) core_arithmetic_eq_lem_15176

end ArtinDedekindLSeries
