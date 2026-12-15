import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace ArtinGaloisNs2944

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem deg_le_lem_38 (D : SchemesCurvesNs8 L K) (h : ∀ Q, 0 ≤ D Q) (P : Place L K) : D P ≤ D.deg_ne_lem := by
  classical
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem artin_galois_eq_lem_10198 (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem finrank_card_le_lem_54 (hC : LinearRecurrenceNs64) (h_step_hyp_19088 : ConvexMeasureNs1594) (X : Frame L K) (P Q : Place L K) (x : K)
    (hxP : P.nat_deg_exists_lem x = 1) (hxQ : Q.nat_deg_exists_lem x = -1) (hxR : ∀ R : Place L K, R ≠ P → R ≠ Q → R.nat_deg_exists_lem x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (arithmeticAction φ P = P → arithmeticAction φ Q = Q → IsAbsExistsPred256 φ P * IsAbsExistsPred256 φ Q = 1) ∧ (arithmeticAction φ P = Q → arithmeticAction φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := h_step_hyp_19088 L K X
  have hbij := (hA φ φ).2.2.2.1
  have matrix_linear_mem_lem_1702 := (hA φ φ).2.2.2.2.1
  have hM := hC.val_eq_lem_308
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.artin_galois_eq_zero_lem_4] at hxP
    exact absurd hxP (by norm_num)
  have h_ne_zero_hyp_1712 : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have h_step_hyp_30152 : ∀ R : Place L K, R.nat_deg_exists_lem (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(arithmeticAction φ R').sum_prod_ne_zero_lem_10 hM h_ne_zero_hyp_1712 hx0, (matrix_linear_mem_lem_1702 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : arithmeticAction φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : arithmeticAction φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.val_fld_4084 L K _ (fun R => Or.inr (h_step_hyp_30152 R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero h_ne_zero_hyp_1712 hx0 hc
    have mvpolyPolyMatrixDef_154 := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have h_step_hyp_46874 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.val_iff_lem_102 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, hxP, zpow_one] at mvpolyPolyMatrixDef_154
    rw [hc, Q.val_iff_lem_102 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816, hxQ, zpow_neg_one] at h_step_hyp_46874
    have h_ne_zero_hyp_1326 : IsAbsExistsPred256 φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at h_step_hyp_46874
      exact hc0 h_step_hyp_46874
    rw [← mvpolyPolyMatrixDef_154, h_step_hyp_46874, inv_mul_cancel₀ h_ne_zero_hyp_1326]
  · intro hP hQ
    have h_step_hyp_30152 : ∀ R : Place L K, R.nat_deg_exists_lem (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ h_ne_zero_hyp_1712 hx0, (matrix_linear_mem_lem_1702 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : arithmeticAction φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : arithmeticAction φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.val_fld_4084 L K _ (fun R => Or.inr (h_step_hyp_30152 R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero h_ne_zero_hyp_1712 hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact artin_galois_eq_lem_10198 (φ ^ 2) x hgen h2

theorem polynomial_rings_exists_lem_18 (hC : LinearRecurrenceNs64) (X : Frame L K) (P Q : Place L K) (x : K)
    (hxP : P.nat_deg_exists_lem x = 1) (hxQ : Q.nat_deg_exists_lem x = -1) (hxR : ∀ R : Place L K, R ≠ P → R ≠ Q → R.nat_deg_exists_lem x = 0)
    (R : Place L K) (h_ne_hyp_272 : R ≠ P) (val_fld_3994 : R ≠ Q) : X.K R = -R.nat_deg_exists_lem (X.D x) := by
  have hM := hC.val_eq_lem_308
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.artin_galois_eq_zero_lem_4] at hxP
    exact absurd hxP (by norm_num)
  have h_step_hyp_39710 : ∀ R' : Place L K, R' ≠ Q → R'.suppSumProdDef 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1284 : R.suppSumProdDef 1 t := by rw [ht]; exact R.matrix_linear_prop_lem_254 hC.val_fld_4816 (h_step_hyp_39710 R val_fld_3994)
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.val_fld_270 L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have h_step_hyp_16312 : ∀ R' : Place L K, R' ≠ Q → R'.suppSumProdDef 0 t := fun R' h => by
    rw [ht]; exact R'.matrix_linear_eq_lem_4472 hM hC.artinGaloisDef_482 (h_step_hyp_39710 R' h) (R'.artin_galois_eq_lem_1500 hC.val_fld_270 _)
  have h_step_hyp_22374 : Q.suppSumProdDef (-1) t := by
    rw [ht]
    exact Q.matrix_linear_eq_lem_4472 hM hC.artinGaloisDef_482 (Or.inr (le_of_eq hxQ.symm)) (Q.sum_mem_lem_1812 (by norm_num) (Q.artin_galois_eq_lem_1500 hC.val_fld_270 _))
  have hD0 : ∀ R', 0 ≤ (core_arithmetic_eq_lem_300 L t + Finsupp.single Q 1 : SchemesCurvesNs8 L K) R' := by
    intro R'
    rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 matrix_linear_exists_lem_1318, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).1 h_step_hyp_22374
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).1 (h_step_hyp_16312 R' h)
      omega
  have hs1 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single Q (1 : ℤ) : SchemesCurvesNs8 L K) = 1 := by simp [SchemesCurvesNs8.deg_ne_lem]
  have hle := deg_le_lem_38 _ hD0 R
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 L K t matrix_linear_exists_lem_1318, zero_add, hs1, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 matrix_linear_exists_lem_1318,
    Finsupp.single_apply, if_neg (Ne.symm val_fld_3994)] at hle
  have hto : R.nat_deg_exists_lem t = 1 := by
    have := (R.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).1 core_arithmetic_eq_lem_1284
    omega
  have h_step_hyp_24056 : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.val_fld_2682 L K X R t hto, h_step_hyp_24056]

theorem matrix_linear_exists_lem_400 (hC : LinearRecurrenceNs64) (X : Frame L K) (P Q : Place L K) (hg : genus L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.nat_deg_exists_lem x = 1) (hxQ : Q.nat_deg_exists_lem x = -1) (hxR : ∀ R : Place L K, R ≠ P → R ≠ Q → R.nat_deg_exists_lem x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) = 1 ∧
      Q.val (y * (Q.polynomial_rings_exists_lem_18 / X.D Q.polynomial_rings_exists_lem_18) ^ 2) = 1 := by
  have hM := hC.val_eq_lem_308
  have hI := hC.val_fld_2362
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.artin_galois_eq_zero_lem_4] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨h_coeff_ne_zero_hyp_14, hKP⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hxP
  have hxi : Q.nat_deg_exists_lem x⁻¹ = 1 := by rw [Q.artin_galois_eq_lem_9850 hM hx0, hxQ]; norm_num
  obtain ⟨h_step_hyp_2190, h_step_hyp_10050⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have h_step_hyp_35326 : X.K Q = -(Q.nat_deg_exists_lem (X.D x)) - 2 := by
    have := congrArg Q.nat_deg_exists_lem hlb
    rw [hM L K Q _ _ h_step_hyp_2190 hx0, Q.artin_galois_eq_lem_102 hM, hM L K Q _ _ (inv_ne_zero hx0) h_coeff_ne_zero_hyp_14, Q.artin_galois_eq_lem_9850 hM hx0, hxQ] at this
    rw [h_step_hyp_10050]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_coeff_ne_zero_hyp_14 hx0)
  have hyo : ∀ R : Place L K, R.nat_deg_exists_lem ((X.D x / x) ^ 2) = 2 * (R.nat_deg_exists_lem (X.D x) - R.nat_deg_exists_lem x) := by
    intro R
    rw [R.artin_galois_eq_lem_18 hM (div_ne_zero h_coeff_ne_zero_hyp_14 hx0), R.sum_prod_ne_zero_lem_10 hM h_coeff_ne_zero_hyp_14 hx0]
    push_cast
    ring
  have h_mem_hyp_1954 : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ matrixDef_200 L _
    rw [hI]
    intro R
    rw [R.matrix_linear_iff_lem_570 hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, h_step_hyp_35326]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, polynomial_rings_exists_lem_18 hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : Place L K, SchemesCurvesNs8.deg_ne_lem (Finsupp.single R (2 : ℤ) : SchemesCurvesNs8 L K) = 2 :=
    fun R => by simp [SchemesCurvesNs8.deg_ne_lem]
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).deg_ne_lem = 0 := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.val_fld_3262 L K _ (le_of_eq IsPolyCoeffNatDegLePred6.symm)
  rw [IsPolyCoeffNatDegLePred6] at hdim
  have h_le_hyp_68 : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.val_fld_3990 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 h_mem_hyp_1954)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    obtain ⟨hDz, h_val_ne_zero_hyp_18⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
    have h_step_hyp_54514 := hC.val_fld_2478 L K X P x hx0
    rw [hxP, Int.cast_one] at h_step_hyp_54514
    have IsSumExistsPred28 : P.suppSumProdDef (-(X.K P) - 1) (X.D x / x) := by
      rw [P.matrix_linear_iff_lem_570 (div_ne_zero h_coeff_ne_zero_hyp_14 hx0), P.sum_prod_ne_zero_lem_10 hM h_coeff_ne_zero_hyp_14 hx0, hxP, hKP]
      omega
    have h_step_hyp_29408 := hC.val_fld_2530 L K X P P.polynomial_rings_exists_lem_18 _ hz IsSumExistsPred28
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← h_step_hyp_29408, h_step_hyp_54514]
    have primeSpectrumIdealDef_6 : P.nat_deg_exists_lem s = 0 := by
      rw [hs, P.sum_prod_ne_zero_lem_10 hM (mul_ne_zero (div_ne_zero h_coeff_ne_zero_hyp_14 hx0) h_step_hyp_21172) hDz,
        hM L K P _ _ (div_ne_zero h_coeff_ne_zero_hyp_14 hx0) h_step_hyp_21172, P.sum_prod_ne_zero_lem_10 hM h_coeff_ne_zero_hyp_14 hx0, hxP, hz]
      linarith [hKP, h_val_ne_zero_hyp_18]
    have coreArithmeticDef_2274 : (X.D x / x) ^ 2 * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [coreArithmeticDef_2274, P.artin_galois_eq_zero_lem_8 hC (Or.inr primeSpectrumIdealDef_6.ge), hvs, one_pow]
  · have hz := Q.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have h_step_hyp_21172 := Q.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    obtain ⟨hDz, h_val_ne_zero_hyp_18⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 Q hz
    have h_step_hyp_54514 := hC.val_fld_2478 L K X Q x hx0
    rw [hxQ] at h_step_hyp_54514
    have IsSumExistsPred28 : Q.suppSumProdDef (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.matrix_linear_iff_lem_570 (div_ne_zero h_coeff_ne_zero_hyp_14 hx0), Q.sum_prod_ne_zero_lem_10 hM h_coeff_ne_zero_hyp_14 hx0, hxQ, h_step_hyp_35326]
      omega
    have h_step_hyp_29408 := hC.val_fld_2530 L K X Q Q.polynomial_rings_exists_lem_18 _ hz IsSumExistsPred28
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.polynomial_rings_exists_lem_18 / X.D Q.polynomial_rings_exists_lem_18 := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← h_step_hyp_29408, h_step_hyp_54514]
      push_cast
      ring
    have primeSpectrumIdealDef_6 : Q.nat_deg_exists_lem s = 0 := by
      rw [hs, Q.sum_prod_ne_zero_lem_10 hM (mul_ne_zero (div_ne_zero h_coeff_ne_zero_hyp_14 hx0) h_step_hyp_21172) hDz,
        hM L K Q _ _ (div_ne_zero h_coeff_ne_zero_hyp_14 hx0) h_step_hyp_21172, Q.sum_prod_ne_zero_lem_10 hM h_coeff_ne_zero_hyp_14 hx0, hxQ, hz]
      linarith [h_step_hyp_35326, h_val_ne_zero_hyp_18]
    have coreArithmeticDef_2274 : (X.D x / x) ^ 2 * (Q.polynomial_rings_exists_lem_18 / X.D Q.polynomial_rings_exists_lem_18) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [coreArithmeticDef_2274, Q.artin_galois_eq_zero_lem_8 hC (Or.inr primeSpectrumIdealDef_6.ge), hvs]
    norm_num

end ArtinGaloisNs2944

theorem artin_galois_eq_lem_2228 : IsCoreArithmeticEqPred1976 := by
  intro hC h_step_hyp_19088 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.val_fld_4380 L K P Q hg hPQ
  exact ⟨fun φ => ArtinGaloisNs2944.finrank_card_le_lem_54 hC h_step_hyp_19088 X P Q x hxP hxQ hxR hgen φ,
    ArtinGaloisNs2944.matrix_linear_exists_lem_400 hC X P Q hg hPQ x hxP hxQ hxR⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
