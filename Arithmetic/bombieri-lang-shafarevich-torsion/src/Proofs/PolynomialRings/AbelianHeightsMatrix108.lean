module

public import Proofs.WittSubspace.AbelianHeightsWittSubspace512
public import Proofs.SchemesCurves.SchemesCurvesNs210SchemesCurvesMem
public import Proofs.MatrixLinear.AbelianHeightsAnalyticDetSumEq
public import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
public import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly
public import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
public import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology CombinatoricsGraphAnalyticNs4

private def matrixDef_108 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_eq_of_diff_lem {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (polynomial_rings_eq_lem_1442 : q z ≠ 0) :
    (matrixDef_108 (fun s w => h s w / q w) z).det =
      (matrixDef_108 h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have h_step_hyp_19772 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t core_arithmetic_prop_lem_2528
      have coeff_ne_zero_of_val_lem : a ≠ t := fun h => lt_irrefl _ (h ▸ core_arithmetic_prop_lem_2528)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ core_arithmetic_prop_lem_2528
      simp [hU, coeff_ne_zero_of_val_lem, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv polynomial_rings_eq_lem_1442).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have h_eq_hyp_9734 : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [h_eq_hyp_9734, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have h_eq_hyp_8270 : matrixDef_108 (fun s w => h s w / q w) z =
      (q z)⁻¹ • (matrixDef_108 h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [matrixDef_108, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [matrixDef_108, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [h_eq_hyp_8270, Matrix.det_smul, Matrix.det_mul, h_step_hyp_19772, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ polynomial_rings_eq_lem_1442), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ polynomial_rings_eq_lem_1442),
    one_mul]

private theorem det_eq_of_matrix_lem_18 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → CoreArithmeticNs3768 g M) :
    matrixDef_878 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (matrixDef_108 (fun s w => matrixDef_362 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (matrixDef_108 _ z), matrixDef_878]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [matrixDef_108, Matrix.reindex_apply]

private theorem matrix_det_eq_of_sum_lem_14 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (matrixDef_108 h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [matrixDef_108, Matrix.det_succ_column_zero]
  rfl

private theorem polynomial_rings_ne_zero_lem_492 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : AbelianHeightsNs168 L K g) : m.primeSpectrumCoeffDef L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩ := artin_galois_eq_lem_3364 schemes_curves_eq_lem_186
    schemes_curves_eq_lem_3186 L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := SchemesCurvesNs210.schemes_curves_ne_zero_lem_112 (Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem polynomial_rings_eq_lem_5842 : IsMvpolyPolyMatrixNeZeroPred6 := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ h_eq_hyp_8974 b e V hyb hW
  have h_eq_hyp_1110 := complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448
  have hS : MatrixLinearNs708 i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (matrix_linear_eq_lem_6734 g M τ hτ c).differentiableOn,
    fun Q hQ => h_eq_hyp_1110 g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => matrixDef_362 M τ z c := hS.differentiable
  set c₀ := IsMatrixLinearLtPred38 (g := g) hM with hc₀
  set r : Fin (g + 1) → mvpolyPolyDef_804 hM ρ := fun j => IsDiffMatrixMatrixEventuallyPred hM ρ (e j) with hr
  set TensorLiouvilleStruct26 : Fin (g + 1) → mvpolyPolyDef_804 hM ρ :=
    fun k => algebraMap L (mvpolyPolyDef_804 hM ρ) ((-1 : L) ^ (k : ℕ)) with h_eq_hyp_1098
  have h_eq_hyp_1522 := fun k : Fin (g + 1) => matrix_linear_eq_lem_2038 matrix_linear_eq_lem_6734 h_eq_hyp_1110 g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J matrix_eq_zero_lem_168 h_step_hyp_40550 using h_eq_hyp_1522
  have hω : (∑ k, TensorLiouvilleStruct26 k * r k * J k) = V * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2) := by
    apply smul_left_injective (mvpolyPolyDef_804 hM ρ) (polynomial_rings_ne_zero_lem_492 m₀)
    show (∑ k, TensorLiouvilleStruct26 k * r k * J k) • m₀.primeSpectrumCoeffDef L _ =
      (V * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)) • m₀.primeSpectrumCoeffDef L _
    rw [mul_smul, ← hW, wittSubspaceDef_512, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_eq_zero_lem_168 k, smul_smul]
    simp [h_eq_hyp_1098, hr]
  have h_ne_zero_hyp_2022 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := convex_measure_eq_lem_7588 g M τ hτ c₀
    have h1 := combinatorics_graph_eq_zero_of_mvpoly_poly_lem_6 hρ h0 z
    simp [mvpolyPolyDef_760, mvpolyPolyDef_88] at h1
    exact hz h1
  have h_eq_hyp_4880 : ∀ c, ∀ᶠ z in combinatoricsGraphDef_524 g, ∀ᶠ w in 𝓝 z,
      matrixDef_362 M τ w c₀ ≠ 0 ∧
        matrixDef_862 i τ (IsDiffMatrixMatrixEventuallyPred hM ρ c) w = matrixDef_362 M τ w c / matrixDef_362 M τ w c₀ := by
    intro c
    have h1 := combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_ne_zero_hyp_2022 (P := X c) (k := ((IsDiffMatrixMatrixEventuallyPred hM ρ c : _) : F)) rfl
    filter_upwards [combinatorics_graph_eventually_lem_38 h1] with z hz
    filter_upwards [hz] with w hw
    simpa [mvpolyPolyDef_760, mvpolyPolyDef_88] using hw
  have h_eventually_hyp_170 : ∀ k, ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (TensorLiouvilleStruct26 k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [h_eq_hyp_1098]
    simpa using hz
  have hopen : ∀ᶠ z in combinatoricsGraphDef_524 g,
      (∀ k, ∀ᶠ w in 𝓝 z, matrixDef_362 M τ w c₀ ≠ 0 ∧
        matrixDef_862 i τ (r k) w = matrixDef_362 M τ w (e k) / matrixDef_362 M τ w c₀) ∧
      (∀ k, matrixDef_862 i τ (TensorLiouvilleStruct26 k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, matrixDef_862 i τ (TensorLiouvilleStruct26 k * r k * J k) z =
        matrixDef_862 i τ (TensorLiouvilleStruct26 k * r k) z * matrixDef_862 i τ (J k) z) ∧
      (∀ k, matrixDef_862 i τ (TensorLiouvilleStruct26 k * r k) z = matrixDef_862 i τ (TensorLiouvilleStruct26 k) z * matrixDef_862 i τ (r k) z) ∧
      matrixDef_862 i τ (∑ k, TensorLiouvilleStruct26 k * r k * J k) z = ∑ k, matrixDef_862 i τ (TensorLiouvilleStruct26 k * r k * J k) z ∧
      matrixDef_862 i τ (V * algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)) z =
        matrixDef_862 i τ V z * matrixDef_862 i τ (algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)) z ∧
      matrixDef_862 i τ (algebraMap L (mvpolyPolyDef_804 hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => h_eq_hyp_4880 (e k)).and ((eventually_all.2 h_eventually_hyp_170).and
      ((eventually_all.2 fun k => combinatorics_graph_eventually_lem_18 hS (TensorLiouvilleStruct26 k * r k) (J k)).and
      ((eventually_all.2 fun k => combinatorics_graph_eventually_lem_18 hS (TensorLiouvilleStruct26 k) (r k)).and
      ((sum_eventually_lem_12 hS Finset.univ fun k => TensorLiouvilleStruct26 k * r k * J k).and
      ((combinatorics_graph_eventually_lem_18 hS V _).and (combinatorics_graph_eventually_lem_32 hS _))))))
  filter_upwards [combinatorics_graph_prop_lem_462 hopen, h_eq_hyp_8974, ae_all_iff.2 h_step_hyp_40550] with z hz h_norm_lt_hyp_44 h_card_hyp_38
  obtain ⟨h_ne_zero_hyp_1034, log_height_finrank_log_le_lem_8, hm1, matrix_linear_eq_zero_lem_508, hsum, h_mem_hyp_500, hya⟩ := hz
  have h_eq_hyp_9360 := fun k => (h_ne_zero_hyp_1034 k).self_of_nhds
  have polynomial_rings_eq_lem_1442 : matrixDef_362 M τ z c₀ ≠ 0 := (h_eq_hyp_9360 0).1
  have diff_deriv_eq_lem_12 : ∀ k (v : Fin g → ℂ), fderiv ℂ (matrixDef_862 i τ (r k)) z v =
      fderiv ℂ (fun w => matrixDef_362 M τ w (e k) / matrixDef_362 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((h_ne_zero_hyp_1034 k).mono fun w hw => hw.2)]
  have h_eq_hyp_322 : matrixDef_862 i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      matrixDef_878 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        matrixDef_362 M τ z c₀ ^ (g + 1) := by
    rw [det_eq_of_matrix_lem_18, ← det_eq_of_diff_lem _ _ z (fun s => hdiff _ z) (hdiff _ z) polynomial_rings_eq_lem_1442,
      matrix_det_eq_of_sum_lem_14, ← h_norm_lt_hyp_44, ← map_pow, ← hya, ← h_mem_hyp_500, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, matrix_linear_eq_zero_lem_508, log_height_finrank_log_le_lem_8, (h_eq_hyp_9360 k).2, mul_assoc, h_card_hyp_38 k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact diff_deriv_eq_lem_12 _ _
  have hb : matrixDef_668 M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have h_ne_zero_hyp_818 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show matrixDef_862 i τ V z = _
  rw [matrixDef_166, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_818) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ polynomial_rings_eq_lem_1442))]
  rw [eq_div_iff (pow_ne_zero _ polynomial_rings_eq_lem_1442)] at h_eq_hyp_322
  linear_combination h_eq_hyp_322

end Arithmetic2.AbelianHeights
