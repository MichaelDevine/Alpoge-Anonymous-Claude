import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.ArtinGaloisNs1712ArtinGaloisEq
import Proofs.ArtinGalois.CArtinGalois248

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial PolynomialRingsNs360 TensorLiouvilleNs66 MatrixLinearNs610 TensorLiouvilleNs66.Z.ArtinGaloisNs1712
open TensorLiouvilleNs66.Z (IsArtinGaloisEqPred1350 WittSubspaceNs8 mvpolyPolyMvpolyDef_328)

namespace ArtinGaloisNs1714.ArtinGaloisNs2774

noncomputable section

theorem finrank_nat_deg_le_of_poly_coeff_lem {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have h_poly_hyp_96 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', h_poly_hyp_96, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := PolynomialRingsNs360.C.AbelianHeightsNs78.convex_measure_le_lem_1108 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') h_poly_hyp_96

theorem artin_galois_prop_of_mvpoly_poly_lem_264 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (PolynomialRingsNs1066 : Finset (MvPolynomial (Fin n) K0))
    (T CoreArithmeticNs782 : Finset (Fin n)) (a : Fin n → Fin n) (ε h_step_hyp_4322 : ℝ)
    (h_step_hyp_48220 : ∀ T' : ℝ, 1 ≤ T' → ∀ MatrixLinearNs1282 : Finset (Fin n → ℂ),
      (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          TensorLiouvilleNs66.IsMvpolyPolyPropPred20 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z) →
      h_step_hyp_4322 * T' ^ ε < (MatrixLinearNs1282.card : ℝ) → ∃ p ∈ MatrixLinearNs1282, IsPolyMatrixDetFrequentlyPred (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 p)
    (sumDef_200 : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range sumDef_200)))
    (h_coeff_eq_hyp_48 : WittSubspaceNs8 T CoreArithmeticNs782 a sumDef_200) (h_le_hyp_6126 : ∀ F ∈ PolynomialRingsNs1066, MvPolynomial.aeval sumDef_200 F = 0)
    (IsPolynomialRingsExistsPred208 : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (sumDef_200 (a i)) (sumDef_200 i)) (h_le_hyp_3122 : ∀ i ∈ CoreArithmeticNs782, 2 ≤ IsPolynomialRingsExistsPred208 i)
    (hNX : ∀ i, (IsPolynomialRingsExistsPred208 i : ℝ) ≤ X)
    (hineq : h_step_hyp_4322 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range sumDef_200)) : ℝ)) :
    ∃ (σ : ℂ →ₐ[K0] ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) ∧ IsPolyMatrixDetFrequentlyPred (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 p ∧
      TensorLiouvilleNs66.artinGaloisDef_534 p = fun i => σ (sumDef_200 i) := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range sumDef_200) with h_log_abs_hyp_20
  have h_mem_hyp_3774 : ∀ i, sumDef_200 i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let matrixLinearDef_1036 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨sumDef_200 i, h_mem_hyp_3774 i⟩
  have schemes_curves_eq_lem_3492 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, matrixLinearDef_1036 ι = fun i => σ (sumDef_200 i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := PolynomialRingsNs360.C.polynomial_rings_eq_lem_4868.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨sumDef_200 i, h_mem_hyp_3774 i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => norm_abs_le_lem_38 w
  choose matrixLinearDef_1552 h_step_hyp_46210 h_step_hyp_60962 h_step_hyp_31480 h_step_hyp_28390 using hlift
  let mvpolyPolyDef_626 : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => matrixLinearDef_1552 (y i)
  have h_step_hyp_16642 : ∀ y, TensorLiouvilleNs66.artinGaloisDef_534 (mvpolyPolyDef_626 y) = y := fun y => funext fun i => h_step_hyp_28390 (y i)
  let MatrixLinearNs1282 : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => mvpolyPolyDef_626 (matrixLinearDef_1036 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => mvpolyPolyDef_626 (matrixLinearDef_1036 ι)) := by
    intro ι ι' h
    have h1 : matrixLinearDef_1036 ι = matrixLinearDef_1036 ι' := by
      have h2 := congrArg TensorLiouvilleNs66.artinGaloisDef_534 h
      simp only [h_step_hyp_16642] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) h_log_abs_hyp_20 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (MatrixLinearNs1282.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have h_exists_hyp_196 : ∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        TensorLiouvilleNs66.IsMvpolyPolyPropPred20 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := schemes_curves_eq_lem_3492 ι
    have h_step_hyp_35116 : ∀ i, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (matrixLinearDef_1036 ι (a i)) (matrixLinearDef_1036 ι i) := by
      intro i
      rw [hσ]
      exact ((TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_iff_lem_502 σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, PolynomialRingsNs360.J.MatrixLinearNs120 g ∧ g.det = (IsPolynomialRingsExistsPred208 i : ℤ) ∧
        PolynomialRingsNs360.IsDetMatrixLtPred g (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i) := by
      intro i
      have h1 : PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i))) (PolynomialRingsNs360.artinGaloisDef_834 (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i)) := by
        rw [← artin_galois_eq_lem_5492 (h_step_hyp_46210 _), ← artin_galois_eq_lem_5492 (h_step_hyp_46210 _)]
        show PolynomialRingsNs360.IsPolynomialRingsExistsPred266 (IsPolynomialRingsExistsPred208 i) (TensorLiouvilleNs66.artinGaloisDef_834 (matrixLinearDef_1552 (matrixLinearDef_1036 ι (a i)))) (TensorLiouvilleNs66.artinGaloisDef_834 (matrixLinearDef_1552 (matrixLinearDef_1036 ι i)))
        rw [h_step_hyp_28390, h_step_hyp_28390]
        exact h_step_hyp_35116 i
      exact PolynomialRingsNs360.J.matrix_linear_eq_lem_4496 (IsPolynomialRingsExistsPred208 i) _ _ (h_step_hyp_46210 _) (h_step_hyp_46210 _) h1
    choose h_step_hyp_1028 h_step_hyp_13988 h_mem_hyp_16 h_le_hyp_15442 using hg
    have h_det_hyp_34 : ∀ i, ((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)).det = (IsPolynomialRingsExistsPred208 i : ℝ) := by
      intro i
      have h := h_mem_hyp_16 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((h_step_hyp_1028 i 0 0 * h_step_hyp_1028 i 1 1 - h_step_hyp_1028 i 0 1 * h_step_hyp_1028 i 1 0 : ℤ)) : ℝ) = ((IsPolynomialRingsExistsPred208 i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i) +
        ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i * (((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i) +
          ((((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (h_le_hyp_15442 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨h_step_hyp_1028 i r s, rfl⟩, ?_⟩,
      ?_, fun i => ⟨h_step_hyp_60962 _, h_step_hyp_31480 _, h_step_hyp_46210 _, ?_, heqR i, fun hi => ⟨h_coeff_eq_hyp_48.2.1 i hi, ?_⟩⟩⟩
    · have hb := det_abs_le_of_matrix_lem_6 ((h_step_hyp_1028 i).map (Int.cast : ℤ → ℝ)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) (a i)) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i)
        (fun r s => ⟨h_step_hyp_1028 i r s, rfl⟩) (by rw [h_det_hyp_34]; exact_mod_cast (by
          have := (h_le_hyp_15442 i).1; rw [h_mem_hyp_16 i] at this; exact_mod_cast this))
        (h_step_hyp_60962 _) (sqrt_le_of_norm_abs_lem (h_step_hyp_46210 _) (h_step_hyp_60962 _) (h_step_hyp_31480 _)) (h_step_hyp_60962 _)
        (sqrt_le_of_norm_abs_lem (h_step_hyp_46210 _) (h_step_hyp_60962 _) (h_step_hyp_31480 _)) (heqR i) r s
      rw [h_det_hyp_34] at hb
      have val_fld_4070 : (0 : ℝ) ≤ IsPolynomialRingsExistsPred208 i := Nat.cast_nonneg _
      have hsq : (IsPolynomialRingsExistsPred208 i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ val_fld_4070 (hNX i) 2
      linarith
    · exact artin_galois_mem_of_mvpoly_poly_lem_140 PolynomialRingsNs1066 _ (by
        rw [h_step_hyp_16642, hσ]
        intro F hF
        rw [matrix_linear_eq_of_matrix_lem_16, h_le_hyp_6126 F hF, map_zero])
    · rw [h_det_hyp_34]
      have := (h_le_hyp_15442 i).1
      rw [h_mem_hyp_16 i] at this
      exact_mod_cast this
    · have hai := h_coeff_eq_hyp_48.2.1 i hi
      have hM := h_le_hyp_15442 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (h_step_hyp_1028 i).det := by rw [h_mem_hyp_16 i]; exact_mod_cast h_le_hyp_3122 i hi
      have := artin_galois_ne_zero_of_matrix_det_lem_4 (h_step_hyp_1028 i) (mvpolyPolyDef_626 (matrixLinearDef_1036 ι) i) (h_step_hyp_46210 _) (h_step_hyp_13988 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have val_fld_5822 : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : h_step_hyp_4322 * (10 * X ^ 2) ^ ε < (MatrixLinearNs1282.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨p, hp, hacc⟩ := h_step_hyp_48220 _ val_fld_5822 MatrixLinearNs1282 h_exists_hyp_196 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hp
  obtain ⟨σ, hσ⟩ := schemes_curves_eq_lem_3492 ι
  refine ⟨σ, p, fun i => ?_, hacc, ?_⟩
  · rw [← hι]; exact h_step_hyp_46210 _
  · rw [← hι, h_step_hyp_16642, hσ]

theorem sqrt_le_lem_150 (M : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hM : 0 ≤ M) :
    (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 2 * Real.sqrt M := by
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h_le_hyp_5262 : (κ : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e1 : (10 * (M ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) =
      (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) * Real.sqrt M := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← pow_mul, ← Real.rpow_natCast M (κ * 2),
      ← Real.rpow_mul hM, Real.sqrt_eq_rpow,
      show ((κ * 2 : ℕ) : ℝ) * (1 / ((4 * κ : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp; ring]
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc (10 : ℝ) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) ≤ 10 ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith))
    _ ≤ 16 ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

theorem artin_galois_lt_lem_102 (A D c d : ℝ) (κ : ℕ) (hκ : 1 ≤ κ) (hA : 1 ≤ A) (hD : 1 ≤ D) (hc : 0 ≤ c)
    (hd : 8 * A * D * c ^ 2 < d) :
    c * (10 * ((2 * A * (D * d)) ^ κ) ^ 2) ^ ((1 : ℝ) / ((4 * κ : ℕ) : ℝ)) < d := by
  have h_dvd_hyp_98 : 0 ≤ 8 * A * D * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (sq_nonneg c)
  have core_arithmetic_exists_lem_828 : 0 < d := lt_of_le_of_lt h_dvd_hyp_98 hd
  have hM : 0 ≤ 2 * A * (D * d) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by linarith) core_arithmetic_exists_lem_828.le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sqrt_le_lem_150 _ κ hκ hM) hc) ?_
  have hs := Real.sq_sqrt hM
  have h2 : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 < d ^ 2 := by
    have e : (c * (2 * Real.sqrt (2 * A * (D * d)))) ^ 2 = 4 * c ^ 2 * (2 * A * (D * d)) := by
      rw [mul_pow, mul_pow, hs]; ring
    rw [e]; nlinarith [mul_lt_mul_of_pos_right hd core_arithmetic_exists_lem_828]
  exact lt_of_pow_lt_pow_left₀ 2 core_arithmetic_exists_lem_828.le h2

theorem artin_galois_eq_lem_10196 (h_step_hyp_34352 : MatrixLinearNs610.ArtinGaloisNs1842) : CoreArithmeticNs234 := by
  intro A B ν n δ D r K x PolynomialRingsNs1066 hH hFG hδ halg mvpoly_poly_submodule_exists_lem_6 hrn h_le_hyp_6126
  classical
  obtain ⟨IsMvpolyPolyCoeffNeZeroPred, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have prop_fld_846 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  obtain ⟨⟨T, CoreArithmeticNs782, a⟩, h_le_hyp_10288, h_coeff_eq_hyp_48⟩ := card_le_lem_620 x r mvpoly_poly_submodule_exists_lem_6
  have h_le_hyp_5486 : T.card ≤ r := h_le_hyp_10288
  have hfd : FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin fun y hy => by
      obtain ⟨i, rfl⟩ := hy; exact (halg i).isIntegral
  have core_arithmetic_eq_lem_3242 : 0 < Module.finrank K (IntermediateField.adjoin K (Set.range x)) := Module.finrank_pos
  have hD1 : 0 < D := lt_of_lt_of_le Module.finrank_pos hrank
  set d := Module.finrank K (IntermediateField.adjoin K (Set.range x)) with hd
  have IsPolyCoeffNatDegLePred6 : ∀ i, IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) (x i) ∧ (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) (x i)).natDegree ≤ D * d := by
    intro i
    have hxi : x i ∈ IntermediateField.adjoin K (Set.range x) :=
      IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    have hint : IsIntegral K (x i) := (halg i).isIntegral
    obtain ⟨h1, h2⟩ := finrank_nat_deg_le_of_poly_coeff_lem K₀ (x i) ((minpoly K (x i)).map (algebraMap K ℂ))
      (Polynomial.map_ne_zero (minpoly.ne_zero hint))
      (fun j => by rw [Polynomial.coeff_map]; exact prop_fld_846 _ ((minpoly K (x i)).coeff j).2)
      (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K (x i))
    refine ⟨h1, h2.trans (Nat.mul_le_mul hrank ?_)⟩
    have e : minpoly K (x i) =
        minpoly K (⟨x i, hxi⟩ : IntermediateField.adjoin K (Set.range x)) :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K (Set.range x)) ℂ).injective ⟨x i, hxi⟩
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K ℂ).injective, e]
    haveI : Module.Free K (IntermediateField.adjoin K (Set.range x)) := Module.Free.of_divisionRing _ _
    exact minpoly.natDegree_le _
  have hL := h_step_hyp_34352 (A : ℝ) B (by exact_mod_cast hH.one) hH.abc IsMvpolyPolyCoeffNeZeroPred t ht (D * d)
  have h_eq_hyp_8180 := h_coeff_eq_hyp_48
  obtain ⟨h_step_hyp_12602, h_step_hyp_20124, -, hoff⟩ := h_eq_hyp_8180
  have hN : ∀ i, ∃ N : ℕ, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (x (a i)) (x i) ∧ (i ∈ CoreArithmeticNs782 → 2 ≤ N) ∧
      (N : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound B := by
    intro i
    by_cases hi : i ∈ CoreArithmeticNs782
    · have hai : a i = i := h_step_hyp_20124 i hi
      obtain ⟨N, hN2, h_le_hyp_4398, h_eq_hyp_1912⟩ := (hL.2 (x i) (IsPolyCoeffNatDegLePred6 i).1 (IsPolyCoeffNatDegLePred6 i).2 ((h_step_hyp_12602 i).1 hi)).2
      exact ⟨N, by rw [hai]; exact h_eq_hyp_1912, fun _ => hN2, h_le_hyp_4398⟩
    · obtain ⟨-, hac, N, log_le_fld_16⟩ := hoff i hi
      have h_not_hyp_142 : ¬ PolynomialRingsNs360.IsCM (x (a i)) := fun h => hac ((h_step_hyp_12602 (a i)).2 h)
      exact ⟨N, log_le_fld_16, fun h => absurd h hi,
        hL.1 _ _ N (IsPolyCoeffNatDegLePred6 (a i)).1 (IsPolyCoeffNatDegLePred6 i).1 (IsPolyCoeffNatDegLePred6 (a i)).2 (IsPolyCoeffNatDegLePred6 i).2 h_not_hyp_142 log_le_fld_16⟩
  choose IsPolynomialRingsExistsPred208 h_step_hyp_50134 h_step_hyp_56274 h_step_hyp_30028 using hN
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hH.one
  have h_le_hyp_4920 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have schemes_curves_mem_lem_272 : 1 ≤ ackermannBound B := Nat.one_le_iff_ne_zero.2 (by unfold MatrixLinearNs610.ackermannBound; positivity)
  have h_le_hyp_4568 : (1 : ℝ) ≤ ((D * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hM1 : (1 : ℝ) ≤ 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) := by nlinarith
  by_cases h_step_hyp_47216 : (d : ℝ) ≤ 8 * (A : ℝ) * (D : ℝ) * ((ν δ : ℕ) : ℝ) ^ 2
  · left
    refine ⟨a i0, i0, IsPolynomialRingsExistsPred208 i0, ?_, h_step_hyp_50134 i0, fun h => ?_⟩
    · have h1 : 2 * (A : ℝ) * ((D * d : ℕ) : ℝ) ≤ (((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h_step_hyp_47216
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith) : (0 : ℝ) ≤ 2 * A * D)
        push_cast; nlinarith [this]
      have h2 : (IsPolynomialRingsExistsPred208 i0 : ℝ) ≤ (((4 * A * D * ν δ) ^ (2 * ackermannBound B) : ℕ) : ℝ) := by
        calc (IsPolynomialRingsExistsPred208 i0 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound B := h_step_hyp_30028 i0
          _ ≤ ((((4 * A * D * ν δ : ℕ) : ℝ)) ^ 2) ^ ackermannBound B := pow_le_pow_left₀ (by linarith) h1 _
          _ = (((4 * A * D * ν δ) ^ (2 * ackermannBound B) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; ring
      exact_mod_cast h2
    · by_cases hi : i0 ∈ CoreArithmeticNs782
      · exact h_step_hyp_56274 i0 hi
      · exact absurd (by rw [← h]; exact (hoff i0 hi).1) matrix_linear_eq_zero_lem_1390
  · right
    push_neg at h_step_hyp_47216
    have h_tot_deg_le_hyp_52 : ∀ G ∈ mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066, G.totalDegree ≤ δ := by
      intro G hG
      simp only [TensorLiouvilleNs66.Z.mvpolyPolyMvpolyDef_328, Finset.mem_image] at hG
      obtain ⟨MatrixLinearNs1222, h_ne_zero_hyp_1506, rfl⟩ := hG
      have h1 : (MvPolynomial.map (algebraMap K ℂ) MatrixLinearNs1222).totalDegree ≤ MatrixLinearNs1222.totalDegree := by
        simp only [MvPolynomial.totalDegree]
        exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
      exact h1.trans (h_le_hyp_6126 MatrixLinearNs1222 h_ne_zero_hyp_1506).1
    have h_step_hyp_48220 : ∀ T' : ℝ, 1 ≤ T' → ∀ MatrixLinearNs1282 : Finset (Fin n → ℂ),
        (∀ z ∈ MatrixLinearNs1282, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
          (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
            TensorLiouvilleNs66.IsMvpolyPolyPropPred20 (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 g z) →
        (ν δ : ℝ) * T' ^ ((1 : ℝ) / ((4 * ackermannBound B : ℕ) : ℝ)) < (MatrixLinearNs1282.card : ℝ) →
          ∃ p ∈ MatrixLinearNs1282, IsPolyMatrixDetFrequentlyPred (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 p :=
      fun T' hT' MatrixLinearNs1282 h_mem_hyp_4102 hlt => hH.tensorPower n le_rfl δ (mvpolyPolyMvpolyDef_328 PolynomialRingsNs1066) a CoreArithmeticNs782 T' MatrixLinearNs1282 h_tot_deg_le_hyp_52 hT' h_mem_hyp_4102 hlt
    have hX : (1 : ℝ) ≤ (2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound B := one_le_pow₀ hM1
    have hineq : (ν δ : ℝ) * (10 * ((2 * (A : ℝ) * ((D * d : ℕ) : ℝ)) ^ ackermannBound B) ^ 2) ^
        ((1 : ℝ) / ((4 * ackermannBound B : ℕ) : ℝ)) < (d : ℝ) := by
      have := artin_galois_lt_lem_102 (A : ℝ) (D : ℝ) (ν δ : ℝ) (d : ℝ) (ackermannBound B) schemes_curves_mem_lem_272 hA1 h_le_hyp_4920 (Nat.cast_nonneg _) h_step_hyp_47216
      rw [Nat.cast_mul]; exact this
    obtain ⟨σ, p, h_step_hyp_55206, hacc, h_le_hyp_1098⟩ := artin_galois_prop_of_mvpoly_poly_lem_264 K PolynomialRingsNs1066 T CoreArithmeticNs782 a _ _ h_step_hyp_48220 x hfd h_coeff_eq_hyp_48
      (fun F hF => (h_le_hyp_6126 F hF).2) IsPolynomialRingsExistsPred208 _ hX h_step_hyp_50134 h_step_hyp_56274 h_step_hyp_30028 hineq
    exact ⟨σ, T, CoreArithmeticNs782, a, p, h_le_hyp_5486, h_coeff_eq_hyp_48, h_step_hyp_55206, hacc, h_le_hyp_1098⟩

end

end ArtinGaloisNs1714.ArtinGaloisNs2774

namespace ArtinGaloisNs1714

theorem artin_galois_eq_lem_3884 : MatrixLinearNs610.MatrixLinearNs392 → MatrixLinearNs610.ArtinGaloisNs1842 → CoreArithmeticNs234 := fun _ h => ArtinGaloisNs1714.ArtinGaloisNs2774.artin_galois_eq_lem_10196 h

end ArtinGaloisNs1714
