module
public import Proofs.MatrixLinear.AbelianHeightsMatchingMatrixLinearMatching

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

theorem artin_galois_eq_lem_6478 : IsArtinGaloisEqPred528 := by
  intro h_step_hyp_45128 hprime h_step_hyp_34084 h_step_hyp_18382 log_height_finrank_le_lem_62 hgen _ M hM h_dvd_hyp_98 K _ A σ Ω h_step_hyp_61992 h_step_hyp_23210 L _ _ _ j i y h_step_hyp_15792 hy
    h_exists_hyp_262
  obtain ⟨U, t, u, N, matrix_linear_eq_lem_5150, diff_det_eq_of_matrix_lem_6, det_exists_lem_30⟩ := h_step_hyp_23210
  haveI : (mvpolyPolyIdealDef_176 L i Ω M).IsPrime := hprime A.dim M L i Ω h_step_hyp_61992
  obtain ⟨h_eq_hyp_5626, -, hindep⟩ := h_step_hyp_18382 K A σ U t u N M hM matrix_linear_eq_lem_5150 diff_det_eq_of_matrix_lem_6
  have h_step_hyp_8264 : X (IsMatrixLinearLtPred38 hM) ∉ mvpolyPolyIdealDef_176 L i Ω M := h_step_hyp_34084 A.dim M hM L i Ω h_step_hyp_61992
  have h_step_hyp_61424 : mvpolyPolyPrimeDef_18 M L i Ω (X (IsMatrixLinearLtPred38 hM)) ≠ 0 := fun h0 =>
    h_step_hyp_8264 (by rw [← schemes_curves_eq_lem_3860]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, MatrixLinearMatchingNs2 M A i Ω (A.matrixDef_676 u N M)
      (mvpolyPolyPrimeDef_18 M L i Ω (X c) / mvpolyPolyPrimeDef_18 M L i Ω (X (IsMatrixLinearLtPred38 hM))) := fun c =>
    matrix_linear_prop_of_sum_lem_56 h_step_hyp_45128 h_step_hyp_61992 hM h_step_hyp_8264
      (log_height_finrank_le_lem_62 M hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992 ⟨matrix_linear_eq_lem_5150, diff_det_eq_of_matrix_lem_6, det_exists_lem_30⟩ L j i y h_step_hyp_15792 hy h_exists_hyp_262 c)
  have h_step_hyp_37170 : ∀ P : MvPolynomial (CoreArithmeticNs3768 A.dim M) L,
      aeval (fun c => mvpolyPolyPrimeDef_18 M L i Ω (X c) /
        mvpolyPolyPrimeDef_18 M L i Ω (X (IsMatrixLinearLtPred38 hM))) P ∈
        mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.SchemesCurvesStruct8, ∃ x ∈ mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω),
      MatrixLinearMatchingNs M A i Ω (A.matrixDef_676 u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨CoreArithmeticNs2152, -, h_prod_ne_zero_hyp_6, h_step_hyp_40320, h_step_hyp_27286⟩ := matrix_linear_exists_of_mvpoly_poly_lem_18 (A := A) h_step_hyp_45128 h_step_hyp_61992 h_step_hyp_8264
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, h_step_hyp_48208, hV, coeff_ne_zero_of_val_lem, hf, hPQ⟩ :=
      hgen M hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992 ⟨matrix_linear_eq_lem_5150, diff_det_eq_of_matrix_lem_6, det_exists_lem_30⟩ f CoreArithmeticNs2152 h_prod_ne_zero_hyp_6 h_step_hyp_40320
    obtain ⟨m, w, MatrixLinearNs342, h_mvpoly_poly_hyp_86, hw, h_step_hyp_54458, h_step_hyp_55480, h_step_hyp_53132, h_step_hyp_4854⟩ := mvpoly_poly_exists_lem_238 i P Q hP hQ
    let ρ := mvpolyPolyPrimeDef_18 M L i Ω
    let zc := IsMatrixLinearLtPred38 (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := mvpolyPolyDef_142 i Ω M (X zc ^ e)
    have hD : ∀ z, mvpolyPolyDef_142 i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = mvpolyPolyDef_142 i Ω M (X zc) z ^ e := by simp [D, mvpolyPolyDef_142]
      rw [this]
      exact pow_ne_zero _ hz
    have h_step_hyp_33150 : ∀ (R : MvPolynomial (CoreArithmeticNs3768 A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', mvpolyPolyDef_142 i Ω M (X zc) z ≠ 0) → SchemesCurvesConeNs2 M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => mvpolyPolyDef_142 i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let artinGaloisDef_864 : Fin (m + m) → MvpolyPolyPrimeStruct36 M L i Ω :=
      Fin.append (fun j => ρ (MatrixLinearNs342 j) / ρ (X zc) ^ e) (fun j => ρ (h_mvpoly_poly_hyp_86 j) / ρ (X zc) ^ e)
    have h_step_hyp_11284 : ∀ q, MatrixLinearMatchingNs2 M A i Ω (A.matrixDef_676 u N M) (artinGaloisDef_864 q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [artinGaloisDef_864, Fin.append_left]
        rw [matrix_linear_eq_of_mvpoly_poly_lem_298 ρ h_step_hyp_61424 (h_step_hyp_54458 j)]
        exact matrix_linear_prop_of_mvpoly_poly_lem_330 hrep _
      | right j =>
        simp only [artinGaloisDef_864, Fin.append_right]
        rw [matrix_linear_eq_of_mvpoly_poly_lem_298 ρ h_step_hyp_61424 (h_step_hyp_55480 j)]
        exact matrix_linear_prop_of_mvpoly_poly_lem_330 hrep _
    obtain ⟨n, a, artin_galois_prop_of_ideal_lem_22, hrv⟩ := matrix_linear_prop_lem_1074 _ artinGaloisDef_864 h_step_hyp_11284
    have h_step_hyp_56252 : ∀ j, artinGaloisDef_864 (Fin.castAdd m j) = ρ (MatrixLinearNs342 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have h_step_hyp_55972 : ∀ j, artinGaloisDef_864 (Fin.natAdd m j) = ρ (h_mvpoly_poly_hyp_86 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let matrix_det_ne_zero_of_lin_indep_lem_4 := Module.finBasis K L
    let d := Module.finrank K L
    let mvpolyPolyDef_420 : Fin m → Fin d → A.SchemesCurvesStruct8 := fun j l =>
      ∑ k, algebraMap K A.SchemesCurvesStruct8 (matrix_det_ne_zero_of_lin_indep_lem_4.repr (a (Fin.natAdd m j) k) l) * (f * artin_galois_prop_of_ideal_lem_22 k) +
        ∑ k, algebraMap K A.SchemesCurvesStruct8 (matrix_det_ne_zero_of_lin_indep_lem_4.repr (-a (Fin.castAdd m j) k) l) * artin_galois_prop_of_ideal_lem_22 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (matrix_det_ne_zero_of_lin_indep_lem_4.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (matrix_det_ne_zero_of_lin_indep_lem_4.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have h_le_hyp_1368 : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.SchemesCurvesConeNs (A.matrixDef_676 u N M) f hf' V' →
        (∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (artin_galois_prop_of_ideal_lem_22 k) (hh k) V') →
        ∀ j l, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (mvpolyPolyDef_420 j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv h_step_hyp_33808 j l
      exact ((A.sum_eq_lem_2094 (A.matrixDef_676 u N M) _ (fun k => f * artin_galois_prop_of_ideal_lem_22 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (h_step_hyp_33808 k)).add A _
        (A.sum_eq_lem_2094 (A.matrixDef_676 u N M) _ artin_galois_prop_of_ideal_lem_22 hh h_step_hyp_33808)).congr A _ fun z _ => rfl
    have h_step_hyp_50248 : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (matrix_det_ne_zero_of_lin_indep_lem_4 l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [sum_eq_lem_1214 matrix_det_ne_zero_of_lin_indep_lem_4 σ i h_step_hyp_15792, sum_eq_lem_1214 matrix_det_ne_zero_of_lin_indep_lem_4 σ i h_step_hyp_15792 (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have witt_subspace_eq_zero_lem_174 : ∀ j l, mvpolyPolyDef_420 j l = 0 := by
      obtain ⟨PolynomialRingsNs1990, h_step_hyp_56246, hV1, hne1, hh, h_step_hyp_33808, h_step_hyp_17194⟩ := hrv V hV coeff_ne_zero_of_val_lem
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have matrixLinearDef_1242 : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (matrix_det_ne_zero_of_lin_indep_lem_4 (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← h_step_hyp_15792, RingHom.comp_apply]
        have := (linearIndependent_smul matrix_det_ne_zero_of_lin_indep_lem_4.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ PolynomialRingsNs1990, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          mvpolyPolyDef_142 i Ω M (MatrixLinearNs342 j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z / D z := by
        intro j z hz
        have h1 := h_step_hyp_17194 (Fin.castAdd m j)
        have h2 := h_step_hyp_17194 (Fin.natAdd m j)
        rw [h_step_hyp_56252] at h1
        rw [h_step_hyp_55972] at h2
        exact ⟨h1.schemes_curves_mem_lem_6 (h_step_hyp_33150 _ _ fun z hz => h_step_hyp_27286 z (h_step_hyp_48208 (h_step_hyp_56246 hz))) z hz,
          h2.schemes_curves_mem_lem_6 (h_step_hyp_33150 _ _ fun z hz => h_step_hyp_27286 z (h_step_hyp_48208 (h_step_hyp_56246 hz))) z hz⟩
      have core_arithmetic_eq_lem_7230 := hindep _ (fun q => i (matrix_det_ne_zero_of_lin_indep_lem_4 (e'.symm q).1) * w (e'.symm q).2)
        (fun q => mvpolyPolyDef_420 (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        PolynomialRingsNs1990 hV1 hne1 matrixLinearDef_1242 (fun q => h_le_hyp_1368 PolynomialRingsNs1990 h hh (hf.mono A _ h_step_hyp_56246) h_step_hyp_33808 _ _) (fun z hz => by
          obtain ⟨hQz, h_step_hyp_52662⟩ := hPQ z (h_step_hyp_56246 hz)
          have hDz := hD z (h_step_hyp_27286 z (h_step_hyp_48208 (h_step_hyp_56246 hz)))
          rw [show (∑ q, i (matrix_det_ne_zero_of_lin_indep_lem_4 (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (matrix_det_ne_zero_of_lin_indep_lem_4 p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (matrix_det_ne_zero_of_lin_indep_lem_4 p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (matrix_det_ne_zero_of_lin_indep_lem_4 l) * w j * G h hh j l z =
              w j * (h z * (mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z / D z) - mvpolyPolyDef_142 i Ω M (MatrixLinearNs342 j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← h_step_hyp_50248 h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => matrixDef_362 M Ω z c) P =
              ∑ j, w j * mvpolyPolyDef_142 i Ω M (MatrixLinearNs342 j) z := h_step_hyp_53132 _
          have h_step_hyp_47788 : eval (fun c => matrixDef_362 M Ω z c) Q =
              ∑ j, w j * mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z := h_step_hyp_4854 _
          have key : h z * eval (fun c => matrixDef_362 M Ω z c) Q -
              eval (fun c => matrixDef_362 M Ω z c) P = 0 := by
            rw [h_step_hyp_52662, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, h_step_hyp_47788] at key
          have : ∑ j, w j * (h z * (mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z / D z) -
              mvpolyPolyDef_142 i Ω M (MatrixLinearNs342 j) z / D z) =
              (h z * ∑ j, w j * mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z -
                ∑ j, w j * mvpolyPolyDef_142 i Ω M (MatrixLinearNs342 j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using core_arithmetic_eq_lem_7230 (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := coeff_ne_zero_of_val_lem
    have h_step_hyp_46174 : ∑ j, w j * mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z₁ ≠ 0 := by
      have : eval (fun c => matrixDef_362 M Ω z₁ c) Q =
          ∑ j, w j * mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j) z₁ := h_step_hyp_4854 _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, prop_fld_236⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_step_hyp_46174
    have h_step_hyp_42440 : mvpolyPolyDef_142 i Ω M (h_mvpoly_poly_hyp_86 j₀) z₁ ≠ 0 := right_ne_zero_of_mul prop_fld_236
    have h_step_hyp_27498 : h_mvpoly_poly_hyp_86 j₀ ∉ mvpolyPolyIdealDef_176 L i Ω M := fun hmem =>
      h_step_hyp_42440 ((schemes_curves_iff_of_mvpoly_poly_lem_10 i Ω _).1 hmem z₁)
    refine ⟨ρ (MatrixLinearNs342 j₀) / ρ (h_mvpoly_poly_hyp_86 j₀), ?_, ?_⟩
    · have deriv_coeff_nat_deg_le_lem_6 : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ h_step_hyp_61424
      rw [← div_div_div_cancel_right₀ deriv_coeff_nat_deg_le_lem_6, matrix_linear_eq_of_mvpoly_poly_lem_298 ρ h_step_hyp_61424 (h_step_hyp_54458 j₀),
        matrix_linear_eq_of_mvpoly_poly_lem_298 ρ h_step_hyp_61424 (h_step_hyp_55480 j₀)]
      exact div_mem (h_step_hyp_37170 _) (h_step_hyp_37170 _)
    · intro V₀ h_step_hyp_53970 h_nonempty_hyp_30
      obtain ⟨CoreArithmeticNs1616, h_step_hyp_11498, val_fld_3716, h_step_hyp_33830, h_step_hyp_16178⟩ :=
        matrix_linear_exists_of_mvpoly_poly_lem_18 (A := A) h_step_hyp_45128 h_step_hyp_61992 h_step_hyp_27498 h_step_hyp_53970 h_nonempty_hyp_30
      obtain ⟨CoreArithmeticNs3740, h_step_hyp_53066, val_fld_2744, h_step_hyp_20828, h_step_hyp_60876⟩ :=
        matrix_linear_exists_of_mvpoly_poly_lem_18 (A := A) h_step_hyp_45128 h_step_hyp_61992 h_step_hyp_8264 val_fld_3716 h_step_hyp_33830
      obtain ⟨MatrixLinearNs1474, h_step_hyp_15344, hV2, hne2, hh, h_step_hyp_33808, h_step_hyp_17194⟩ := hrv CoreArithmeticNs3740 val_fld_2744 h_step_hyp_20828
      obtain ⟨hf', AbelianHeightsNs94, h_step_hyp_35050, hV3, h_coeff_ne_zero_hyp_16, -, hfv⟩ := h_eq_hyp_5626 f MatrixLinearNs1474 hV2 hne2
      refine ⟨AbelianHeightsNs94, h_step_hyp_35050.trans (h_step_hyp_15344.trans (h_step_hyp_53066.trans h_step_hyp_11498)), hV3, h_coeff_ne_zero_hyp_16, hf', hfv, MatrixLinearNs342 j₀,
        h_mvpoly_poly_hyp_86 j₀, rfl, fun z hz => ⟨h_step_hyp_16178 z (h_step_hyp_53066 (h_step_hyp_15344 (h_step_hyp_35050 hz))), ?_⟩⟩
      have h_ne_zero_hyp_2022 : ∀ z ∈ AbelianHeightsNs94, mvpolyPolyDef_142 i Ω M (X zc) z ≠ 0 := fun z hz => h_step_hyp_60876 z (h_step_hyp_15344 (h_step_hyp_35050 hz))
      have h_step_hyp_54698 : ∀ k, A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (artin_galois_prop_of_ideal_lem_22 k) (hh k) AbelianHeightsNs94 := fun k =>
        (h_step_hyp_33808 k).mono A _ h_step_hyp_35050
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have core_arithmetic_eq_lem_15176 := h_le_hyp_1368 AbelianHeightsNs94 hf' hh hfv h_step_hyp_54698 j₀ l
        rw [witt_subspace_eq_zero_lem_174 j₀ l] at core_arithmetic_eq_lem_15176
        have h_step_hyp_24178 : A.SchemesCurvesConeNs (A.matrixDef_676 u N M) (0 : A.SchemesCurvesStruct8) (fun _ => 0) AbelianHeightsNs94 := by
          simpa using A.schemes_curves_eq_lem_2124 (A.matrixDef_676 u N M) (0 : K) AbelianHeightsNs94
        exact core_arithmetic_eq_lem_15176.convex_measure_mem_lem_14 A _ h_step_hyp_24178 z hz
      have h_step_hyp_1454 := h_step_hyp_50248 hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at h_step_hyp_1454
      have h1 := h_step_hyp_17194 (Fin.castAdd m j₀)
      have h2 := h_step_hyp_17194 (Fin.natAdd m j₀)
      rw [h_step_hyp_56252] at h1
      rw [h_step_hyp_55972] at h2
      have e1 := (h1.mono h_step_hyp_35050).schemes_curves_mem_lem_6 (h_step_hyp_33150 _ _ h_ne_zero_hyp_2022) z hz
      have e2 := (h2.mono h_step_hyp_35050).schemes_curves_mem_lem_6 (h_step_hyp_33150 _ _ h_ne_zero_hyp_2022) z hz
      rw [e1, e2] at h_step_hyp_1454
      have hDz := hD z (h_ne_zero_hyp_2022 z hz)
      have hQz := h_step_hyp_16178 z (h_step_hyp_53066 (h_step_hyp_15344 (h_step_hyp_35050 hz)))
      rw [eq_div_iff hQz]
      field_simp at h_step_hyp_1454
      linear_combination -h_step_hyp_1454
  choose φ₀ h_step_hyp_44198 hφ using hex
  have h_log_eq_hyp_18 : ∀ f x, MatrixLinearMatchingNs M A i Ω (A.matrixDef_676 u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq h_step_hyp_45128 h_step_hyp_61992 hx
  have h_step_hyp_29932 : ∀ k : K, MatrixLinearMatchingNs M A i Ω (A.matrixDef_676 u N M)
      (algebraMap K A.SchemesCurvesStruct8 k) (algebraMap L _ (algebraMap K L k)) :=
    matrix_linear_prop_lem_804 h_step_hyp_15792
  let φ : A.SchemesCurvesStruct8 →+* mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, h_step_hyp_44198 f⟩
      map_one' := Subtype.ext (h_log_eq_hyp_18 1 1 (by simpa using h_step_hyp_29932 1))
      map_mul' := fun f f' => Subtype.ext (h_log_eq_hyp_18 _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (h_log_eq_hyp_18 0 0 (by simpa using h_step_hyp_29932 0))
      map_add' := fun f f' => Subtype.ext (h_log_eq_hyp_18 _ _ ((hφ f).add (hφ f'))) }
  have h_step_hyp_6570 : ∀ f, ((φ f : mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω)) :
      MvpolyPolyPrimeStruct36 M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨MvpolyPolyPrimeStruct36 M L i Ω, inferInstance, inferInstance, mvpolyPolyPrimeDef_18 M L i Ω, φ,
    schemes_curves_prop_of_prime_lem_4 M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (h_log_eq_hyp_18 _ _ (h_step_hyp_29932 k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let matrix_det_ne_zero_of_lin_indep_lem_4 := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply lin_indep_prop_of_sum_lem_2
    intro g hg
    obtain ⟨V, -, hV, coeff_ne_zero_of_val_lem, h, hh⟩ := MatrixLinearMatchingNs.CoreArithmeticStruct82 n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have witt_subspace_eq_zero_lem_174 : ∑ k, algebraMap L (MvpolyPolyPrimeStruct36 M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have h_step_hyp_30842 := sum_eq_lem_1602 coeff_ne_zero_of_val_lem g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [witt_subspace_eq_zero_lem_174] at h_step_hyp_30842
    have h_step_hyp_21172 : SchemesCurvesConeNs2 M i Ω (0 : MvpolyPolyPrimeStruct36 M L i Ω) (fun _ => 0) V := by
      simpa using schemes_curves_eq_lem_2254 M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := h_step_hyp_30842.schemes_curves_mem_lem_6 h_step_hyp_21172
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => matrix_det_ne_zero_of_lin_indep_lem_4.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (matrix_det_ne_zero_of_lin_indep_lem_4 l) := by
      intro k
      conv_lhs => rw [← matrix_det_ne_zero_of_lin_indep_lem_4.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← h_step_hyp_15792]
      rfl
    have matrixLinearDef_1242 : (letI := σ.toAlgebra; LinearIndependent K fun l => i (matrix_det_ne_zero_of_lin_indep_lem_4 l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← h_step_hyp_15792, RingHom.comp_apply] }
      exact matrix_det_ne_zero_of_lin_indep_lem_4.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have core_arithmetic_eq_lem_7230 := hindep _ (fun l => i (matrix_det_ne_zero_of_lin_indep_lem_4 l))
      (fun l => ∑ k, algebraMap K A.SchemesCurvesStruct8 (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV coeff_ne_zero_of_val_lem matrixLinearDef_1242
      (fun l => A.sum_eq_lem_2094 (A.matrixDef_676 u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using core_arithmetic_eq_lem_7230 l)
    intro k
    exact matrix_det_ne_zero_of_lin_indep_lem_4.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (MvpolyPolyPrimeStruct36 M L i Ω) :=
      S.map (mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω)).val.toRingHom
    have h_step_hyp_43654 : ∀ a : L, algebraMap L (MvpolyPolyPrimeStruct36 M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have h_mem_hyp_1754 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), h_step_hyp_6570 f⟩
    have h_eq_hyp_4880 : ∀ c, mvpolyPolyPrimeDef_18 M L i Ω (X c) /
        mvpolyPolyPrimeDef_18 M L i Ω (X (IsMatrixLinearLtPred38 hM)) ∈ S' := by
      intro c
      obtain ⟨CoreArithmeticNs2152, -, h_prod_ne_zero_hyp_6, h_step_hyp_40320, h_step_hyp_27286⟩ := matrix_linear_exists_of_mvpoly_poly_lem_18 (A := A) h_step_hyp_45128 h_step_hyp_61992 h_step_hyp_8264
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, sumDef_588⟩ := log_height_finrank_le_lem_62 M hM h_dvd_hyp_98 K A σ Ω U t u N h_step_hyp_61992
        ⟨matrix_linear_eq_lem_5150, diff_det_eq_of_matrix_lem_6, det_exists_lem_30⟩ L j i y h_step_hyp_15792 hy h_exists_hyp_262 c
      obtain ⟨h, V, h_step_hyp_48208, hV, coeff_ne_zero_of_val_lem, hf, hrel⟩ := sumDef_588 CoreArithmeticNs2152 h_prod_ne_zero_hyp_6 h_step_hyp_40320
      obtain ⟨V', h_le_hyp_8312, hV', hne', h', hh'⟩ := MatrixLinearMatchingNs.CoreArithmeticStruct82 n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV coeff_ne_zero_of_val_lem
      have hsum := sum_eq_lem_1602 hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have h_step_hyp_37330 : SchemesCurvesConeNs2 M i Ω
          (mvpolyPolyPrimeDef_18 M L i Ω (X c) / mvpolyPolyPrimeDef_18 M L i Ω (X (IsMatrixLinearLtPred38 hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (IsMatrixLinearLtPred38 hM), rfl, fun z hz => ⟨h_step_hyp_27286 z (h_step_hyp_48208 (h_le_hyp_8312 hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.convex_measure_mem_lem_14 A _ ((hf k).mono A _ h_le_hyp_8312) z hz
        simp only [e1, mvpoly_poly_eq_lem_2434]
        rw [← hrel z (h_le_hyp_8312 hz)]
        rfl
      rw [← hsum.eq h_step_hyp_45128 h_step_hyp_61992 hV' hne' h_step_hyp_37330]
      exact sum_mem fun k _ => mul_mem (h_step_hyp_43654 _) (h_mem_hyp_1754 _)
    let I' := S'.toIntermediateField h_step_hyp_43654
    have hle : mvpolyPolyDef_804 hM (mvpolyPolyPrimeDef_18 M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact h_eq_hyp_4880 c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : MvpolyPolyPrimeStruct36 M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end Arithmetic2.AbelianHeights
