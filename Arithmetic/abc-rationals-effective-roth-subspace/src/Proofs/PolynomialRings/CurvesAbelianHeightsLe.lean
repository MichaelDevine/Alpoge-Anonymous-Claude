import Proofs.PolynomialRings.CurvesMvpolyPoly704
import Proofs.WittSubspace.CurvesAbelianHeights626
import Proofs.WittSubspace.CurvesCombinatoricsGraph656
import Proofs.WittSubspace.CurvesAbelianHeightsLe

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def IsAbelianHeightsLePred62 (cm matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + matrix_linear_prop_of_prime_lem_26 a N d * (cm a N d + 1)

private theorem discr_log_abs_le_lem_18 {F : Type} [Field F] [NumberField F]
    (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) :
    1 + Real.log |(discr F : ℝ)| ≤ polynomialRingsDef_362 G α β lam := by
  unfold polynomialRingsDef_362
  linarith [witt_subspace_le_lem_268 G, log_height_le_lem_88 α, log_height_le_lem_88 β, abelian_heights_le_of_mvpoly_poly_lem_30 lam]

theorem mvpoly_poly_exists_of_finrank_lem :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ polynomialRingsDef_362 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ polynomialRingsDef_362 G α β lam ∧
      (AbcStatement.ht t ≤ (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d *
        polynomialRingsDef_362 G α β lam ∨
       ∃ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        MvpolyPolyStruct242 a N ArtinGaloisNs1534 ∧
        Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ (IsAbelianHeightsLePred62
          (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84
          combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84
          combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84
          combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84
          combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam ∧
        (∀ i, (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_340 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤
            (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d *
              polynomialRingsDef_362 G α β lam) ∧
          MvPolynomial.eval z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ polynomialRingsDef_428 a l * (AbcStatement.ht t +
          (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362
            G α β lam)) ∧
        (d : ℝ) * (AbcStatement.ht t - (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424)
          IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam) ≤ artinGaloisDef (Algebra.norm ℤ (z 0)) ∧
        artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t + (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84
          combinatoricsGraphDef_424) IsAbelianHeightsLePred40) a N d * polynomialRingsDef_362 G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative
          (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := discr_log_abs_le_lem_18 G α β lam
  have hL := discr_abs_le_lem_22 F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have abs_eq_lem_1044 : (0 : ℝ) ≤ IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d := Nat.cast_nonneg _
  have h_le_hyp_2628 : (0 : ℝ) ≤ IsAbelianHeightsLePred40 a N d := Nat.cast_nonneg _
  have hc : (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40 a N d : ℝ) =
      IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d +
        IsAbelianHeightsLePred40 a N d * (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d + 1) := by
    push_cast [IsAbelianHeightsLePred62]
    ring
  rw [hc]
  rcases mvpoly_poly_log_height_eq_zero_lem a N d F hd G α β lam hD s t hst with h_step_hyp_47216 |
    ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, s', t', h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, matrix_linear_le_lem_662, h1t, witt_subspace_prop_of_mvpoly_poly_lem_138, hlo, mvpoly_poly_ideal_exists_lem_42, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg h_le_hyp_2628 h1) (by linarith : (0 : ℝ) ≤ polynomialRingsDef_362 G α β lam)]
  right
  obtain ⟨m0, z, h_step_hyp_45502, hm0, hz, h_step_hyp_56588, h_eq_hyp_8056, h_le_hyp_4620, h_step_hyp_21172, hxz⟩ :=
    mvpoly_poly_finrank_ne_zero_lem_2 a N d F hd ArtinGaloisNs1534 s' t' _ (mul_nonneg abs_eq_lem_1044 (by linarith)) hD.a1 hD.N2
      h_step_hyp_46990 polyCoeffSumDef_2 matrix_linear_le_lem_662 h1t witt_subspace_prop_of_mvpoly_poly_lem_138 hw
  generalize polynomialRingsDef_362 G α β lam = X at *
  generalize (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424 a N d : ℝ) = cm at *
  generalize (IsAbelianHeightsLePred40 a N d : ℝ) = matrix_linear_prop_of_prime_lem_26 at *
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have h_nat_deg_hyp_70 : cm * X ≤ (cm + matrix_linear_prop_of_prime_lem_26 * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg h_le_hyp_2628 (by linarith : 0 ≤ cm + 1)) h_step_hyp_61424]
  have h_step_hyp_29984 : matrix_linear_prop_of_prime_lem_26 * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + matrix_linear_prop_of_prime_lem_26 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_le_hyp_2628 (sub_nonneg.2 hX), mul_nonneg abs_eq_lem_1044 h_step_hyp_61424]
  have hqm : matrix_linear_prop_of_prime_lem_26 * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + matrix_linear_prop_of_prime_lem_26 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_le_hyp_2628 (sub_nonneg.2 hX)]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, fun i m => (polyCoeffSumDef_2 i m).trans h_nat_deg_hyp_70, h_step_hyp_51656.trans h_nat_deg_hyp_70,
    h_step_hyp_44044.trans h_nat_deg_hyp_70, fun m => (polynomial_rings_eq_lem_148 m).trans h_nat_deg_hyp_70, hm0.trans h_step_hyp_29984,
    fun i => ⟨(h_step_hyp_45502 i).1, fun m => ((h_step_hyp_45502 i).2.1 m).trans h_step_hyp_29984, (h_step_hyp_45502 i).2.2⟩, fun l => ?_, ?_, ?_,
    h_le_hyp_4620, h_step_hyp_21172, matrix_linear_le_lem_662, hxz⟩
  · have hwt : 0 ≤ polynomialRingsDef_428 a l := by fin_cases l <;> simp [polynomialRingsDef_428]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828).trans h_step_hyp_56588
  · exact h_eq_hyp_8056.trans (mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828)

def wittSubspaceDef_410 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * (4 * polynomialRingsDef_894 a N + 4)

theorem core_arithmetic_le_lem_5578 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    Q ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d) * (c1 a N d + 1) ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    2 * (2 * polynomialRingsDef_894 a N + 1) * c1 a N d ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) := by
  unfold wittSubspaceDef_410
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * polynomialRingsDef_894 a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * polynomialRingsDef_894 a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem polynomial_rings_le_lem_436 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * polynomialRingsDef_340 a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * polynomialRingsDef_340 a N d := by
  unfold polynomialRingsDef_340 polynomialRingsDef_564
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_le_hyp_6090 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (polynomialRingsDef_894 a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (polynomialRingsDef_894 a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (polynomialRingsDef_894 a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (polynomialRingsDef_894 a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem polynomial_rings_le_lem_568 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (matrix_linear_eq_lem_12938 a N d : ℝ) * (1 + c1 a N d * X) + combinatoricsGraphDef_290 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * polynomialRingsDef_894 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / polynomialRingsDef_340 a N d ≤
        (polynomialRingsDef_894 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ polynomialRingsDef_340 a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_eq_hyp_6070 hlo mvpoly_poly_ideal_exists_lem_42 h_step_hyp_4140
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := core_arithmetic_le_lem_5578 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d J₀ Q
  obtain ⟨s1, s2⟩ := polynomial_rings_le_lem_436 ha hN hd
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_step_hyp_61424) h_eq_hyp_6070
  have e1 := below _ linear_recurrence_eq_lem_486
  have e2 := below _ linear_recurrence_eq_lem_500
  have matrix_linear_eq_lem_9940 := below _ linear_recurrence_eq_lem_320
  have matrix_linear_eq_lem_662 := below _ linear_recurrence_eq_lem_844
  have matrix_linear_eq_lem_8308 := below _ linear_recurrence_eq_lem_372
  have core_arithmetic_eq_lem_18972 := below _ core_arithmetic_le_of_matrix_zmod_lem
  push_cast at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * polynomialRingsDef_340 a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * polynomialRingsDef_340 a N d := by
    exact_mod_cast s2
  have h_le_hyp_13392 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have h_le_hyp_7278 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have mvpoly_poly_tot_deg_exists_lem_18 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have matrix_linear_exists_lem_470 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < polynomialRingsDef_340 a N d := by
    have : 0 < polynomialRingsDef_340 a N d := by
      unfold polynomialRingsDef_340 polynomialRingsDef_564; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (polynomialRingsDef_340 a N d : ℝ)
  set n : ℝ := (polynomialRingsDef_894 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
  have h_le_hyp_326 : 0 ≤ c * X := mul_nonneg hc0 h_step_hyp_61424
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have matrix_eq_zero_lem_168 : 0 < m * h := mul_pos (by linarith) infPlaceFinPlaceDiscrDef
  have h_le_hyp_5840 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) infPlaceFinPlaceDiscrDef.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨matrix_eq_zero_lem_168, ?_, by linarith, by linarith, div_nonneg (by linarith) matrix_eq_zero_lem_168.le,
    div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ matrix_eq_zero_lem_168]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ matrix_eq_zero_lem_168]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right h_le_hyp_13392 infPlaceFinPlaceDiscrDef.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h_le_hyp_7278 infPlaceFinPlaceDiscrDef.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_18972.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have core_arithmetic_eq_of_matrix_lem_356 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 matrix_eq_zero_lem_168]
      linarith [mul_le_mul_of_nonneg_right key core_arithmetic_exists_lem_758.le, mul_le_mul_of_nonneg_right r1 infPlaceFinPlaceDiscrDef.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((matrix_linear_eq_lem_12938 a N d : ℝ) + combinatoricsGraphDef_290 a N d) * (1 + c * X) ≤
        ((matrix_linear_eq_lem_12938 a N d : ℝ) + combinatoricsGraphDef_290 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 infPlaceFinPlaceDiscrDef.le]

def polynomialRingsDef_746 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  wittSubspaceDef_410 (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) matrix_linear_prop_of_prime_lem_26)
    (mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704) (abelianHeightsDef_626 combinatoricsGraphDef_424)

theorem polynomial_rings_eq_lem_5858 : IsMvpolyPolyDiscrExistsPred2 (polynomialRingsDef_746 IsAbelianHeightsLePred40) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_eq_hyp_6070
  obtain ⟨core_arithmetic_eq_lem_3242, hX1, hXD, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := mvpoly_poly_exists_of_finrank_lem a N d F hd G α β lam hD s t hst
  have hc1 := (core_arithmetic_le_lem_5578 (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424)
    IsAbelianHeightsLePred40) (mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704)
    (abelianHeightsDef_626 combinatoricsGraphDef_424) a N d J₀ Q).2.2.2.1
  have hcR : (IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40 a N d : ℝ) *
      polynomialRingsDef_362 G α β lam < AbcStatement.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_eq_hyp_6070
  rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 with h_step_hyp_47216 | ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, abs_eq_lem_1044, h_step_hyp_45502, hz,
    hlo, mvpoly_poly_ideal_exists_lem_42, hm0, h_step_hyp_21172, matrix_linear_le_lem_662, hxz⟩
  · linarith
  obtain ⟨E₃, val_fld_2138, h_step_hyp_24206, h_step_hyp_33070⟩ := mvpoly_poly_finrank_le_lem_10 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 _
    (by positivity) h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  set c1 := IsAbelianHeightsLePred62 (IsCombinatoricsGraphLePred84 combinatoricsGraphDef_424) IsAbelianHeightsLePred40
  have hΛ : 0 ≤ (c1 a N d : ℝ) * polynomialRingsDef_362 G α β lam := by positivity
  have h_log_hyp_186 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam := by simpa [polynomialRingsDef_428] using hz 0
  have h_log_hyp_204 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam := by simpa [polynomialRingsDef_428] using hz 2
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_13068, h_step_hyp_4140, h_eq_hyp_6414⟩ := mvpoly_poly_finrank_ne_zero_lem_4 a N d F hd ArtinGaloisNs1534 m0 z E₃ _ _ hΛ
    (by linarith) val_fld_2138 h_step_hyp_46990 polyCoeffSumDef_2 abs_eq_lem_1044 h_log_hyp_186 h_log_hyp_204 hm0 h_step_hyp_21172 matrix_linear_le_lem_662 hxz fun q => (h_step_hyp_45502 q).2.2
  obtain ⟨h_lt_hyp_600, h_lt_hyp_1466, h_le_hyp_3318, matrix_linear_eq_lem_12664, h_le_hyp_8702, h_step_hyp_53892, h_log_hyp_144, h_step_hyp_2296, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_20816⟩ :=
    polynomial_rings_le_lem_568 c1 (mvpolyPolyInjDef_10 (matrixLinearDef_1178 combinatoricsGraphDef_424) mvpolyPolyDef_704)
      (abelianHeightsDef_626 combinatoricsGraphDef_424) a N d J₀ Q hD.a1 hD.N2 core_arithmetic_eq_lem_3242 _ _ _ (artinGaloisDef E) hX1 h_eq_hyp_6070 hlo mvpoly_poly_ideal_exists_lem_42
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * polynomialRingsDef_362 G α β lam) / J = τ at *
  refine ⟨J, ArtinGaloisNs1534, m0, z, τ, E, h_lt_hyp_1466, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_le_hyp_3318,
    h_le_hyp_8702, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_step_hyp_45502 i).1, fun m => ?_, (h_step_hyp_45502 i).2.2⟩, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_4904, h_step_hyp_20816,
    fun p _ σ h_step_hyp_49208 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(polynomialRingsDef_428 a l)) * h_step_hyp_53892)
  · fin_cases l <;> simp [polynomialRingsDef_428] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_step_hyp_45502 i).2.1 m) (Nat.cast_nonneg Q)).trans matrix_linear_eq_lem_12664
  · obtain ⟨h_eq_zero_hyp_70, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩ := h_eq_hyp_6414 p σ h_step_hyp_49208
    exact ⟨_, _, _, h_eq_zero_hyp_70, h_step_hyp_33070 p σ (fun h => h_step_hyp_49208 (h.trans h_step_hyp_13068)) hkp, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩

end ExplicitBounds.Curves
