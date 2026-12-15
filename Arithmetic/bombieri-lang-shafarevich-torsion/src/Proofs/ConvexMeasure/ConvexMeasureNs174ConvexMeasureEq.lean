import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
set_option autoImplicit false

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs174
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem convex_measure_eq_lem_2000 : G.q G.top G.top = 1 := G.convex_measure_eq_lem_2000
theorem deriv_eq_lem_580 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.matrixLinearDef_544 f y = G.matrixLinearDef_544 f' y := by
  simp only [ConvexMeasureNs1070.matrixLinearDef_544, polynomialRingsDef_2, h.fderiv_eq]
theorem core_arithmetic_eq_lem_9230 {X Y : E n →L[ℝ] E n} (h : norm_sum_le_lem X = norm_sum_le_lem Y) : G.sumDef_80 X = G.sumDef_80 Y := by
  simp only [ConvexMeasureNs1070.sumDef_80, h]
theorem cont_eq_lem_324 (X Y : E n →L[ℝ] E n) : norm_sum_le_lem (X - Y) = norm_sum_le_lem X - norm_sum_le_lem Y := by
  unfold norm_sum_le_lem
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1
  abel
theorem cont_eq_lem_326 (X Y : E n →L[ℝ] E n) : G.sumDef_80 (X - Y) = G.sumDef_80 X - G.sumDef_80 Y := by
  simp only [ConvexMeasureNs1070.sumDef_80, cont_eq_lem_324, ContinuousLinearMap.comp_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem convex_measure_eq_lem_2978 (A : V →L[ℂ] V) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem sum_eq_lem_2264 (A : V →L[ℂ] ℂ) {F : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => A (F z)) y :=
  (A.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem convex_measure_eq_of_sum_lem_12 (matrix_linear_le_lem_378 : ∀ w, G.core_arithmetic_iff_lem_206 w = ∑ j, w j • G.a' j) {W : E n → E n} {F : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y)
    (hF : ContDiffAt ℝ ∞ F y) : ContDiffAt ℝ ∞ (fun z => G.core_arithmetic_iff_lem_206 (W z) (F z)) y := by
  have : (fun z => G.core_arithmetic_iff_lem_206 (W z) (F z)) = fun z => ∑ j, W z j • G.a' j (F z) := funext fun z => by
    rw [matrix_linear_le_lem_378]
    simp
  rw [this]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (convex_measure_eq_lem_2978 _ hF)
theorem convex_measure_eq_of_sum_lem_28 (matrix_linear_le_lem_378 : ∀ w, G.core_arithmetic_iff_lem_206 w = ∑ j, w j • G.a' j) (c : ℂ) (w : E n) : G.core_arithmetic_iff_lem_206 (c • w) = c • G.core_arithmetic_iff_lem_206 w := by
  rw [matrix_linear_le_lem_378, matrix_linear_le_lem_378, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_smul c (w j) _

def mvpoly_poly_coeff_ne_zero_lem (k : Fin n) : (E n →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun D := (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I))
  map_add' D D' := by
    change (1 / 2 : ℂ) * ((D _ + D' _) + I * (D _ + D' _)) = _
    ring
  map_smul' c D := by
    change (1 / 2 : ℂ) * (c * D _ + I * (c * D _)) = c * _
    ring
theorem convex_measure_eq_of_diff_lem_40 {φ : E n → ℂ} {D : E n →L[ℝ] ℂ} {y : E n} (h : HasFDerivAt φ D y) (k : Fin n) : polynomialRingsDef_2 k φ y = mvpoly_poly_coeff_ne_zero_lem k D := by
  rw [← h.fderiv]
  rfl
theorem convex_measure_eq_zero_lem_66 (D : E n →L[ℂ] ℂ) (k : Fin n) : mvpoly_poly_coeff_ne_zero_lem k (D.restrictScalars ℝ) = 0 := by
  have : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change (1 / 2 : ℂ) * (D (Pi.single k 1) + I * D (Pi.single k I)) = 0
  rw [this, map_smul, smul_eq_mul]
  linear_combination (1 / 2 * D (Pi.single k 1)) * I_mul_I
theorem sum_eq_of_diff_lem_2 {φ : E n → ℂ} {θ u : E n → E n} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hθ : DifferentiableAt ℝ θ y)
    (hu : DifferentiableAt ℂ u y) (k : Fin n) :
    polynomialRingsDef_2 k (fun z => φ z - ∑ j, θ z j * u z j) y = polynomialRingsDef_2 k φ y - ∑ j, u y j * polynomialRingsDef_2 k (fun z => θ z j) y := by
  have h1 := fun j => (differentiableAt_pi.1 hθ j).hasFDerivAt
  have h2 := fun j => (differentiableAt_pi.1 hu j).hasFDerivAt.restrictScalars ℝ
  have h3 := hφ.hasFDerivAt.sub (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).mul (h2 j))
  refine (convex_measure_eq_of_diff_lem_40 h3 k).trans ?_
  rw [map_sub, map_sum, convex_measure_eq_of_diff_lem_40 hφ.hasFDerivAt]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, convex_measure_eq_zero_lem_66, smul_zero, zero_add, convex_measure_eq_of_diff_lem_40 (h1 j), smul_eq_mul]

variable [FiniteDimensional ℂ V]

theorem propIndicator (H : IsSumEqZeroPred20) {u v : Fin n → ℂ} {c : ℂ} (hc : c ≠ 0)
    (e : ∑ k, u k • G.b k (c • G.top) = ∑ k, v k • G.b k (c • G.top)) (l : Fin n) : u l = v l := by
  obtain ⟨matrix_linear_le_lem_378, -, -, -, -, -, -, -, -, -, polyPrimeDef_4, -, -⟩ := H n V G
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ k, G.q G.top (G.b' l (G.b k G.top)) = if k = l then 1 else 0 := fun k => by
    have : G.b k (G.b' l G.top) + G.b' l (G.b k G.top) = ((1 / 2 : ℂ) * (starRingEnd ℂ ((Pi.single l 1 : E n) k) +
        I * starRingEnd ℂ (I * (Pi.single l 1 : E n) k))) • G.top :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (matrix_linear_le_lem_378 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k)) (Pi.single l 1)).2.1
    rw [(polyPrimeDef_4 l).2, map_zero, zero_add] at this
    rw [this, map_smul, convex_measure_eq_lem_2000, smul_eq_mul, mul_one, Pi.single_apply]
    split_ifs
    · rw [mul_one, map_one, conj_I]
      linear_combination (-1 / 2) * I_mul_I
    · simp
  have := congrArg (fun u => G.q G.top (G.b' l u)) e
  simp only [map_sum, map_smul, matrix_det_ne_zero_of_lin_indep_lem_4, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact mul_right_cancel₀ hc this
theorem sum_eq_lem_420 (H : IsConvexMeasureIffPred20) (g : CoreArithmeticNs1920 n) (w : E n) (c : ℂ) :
    I • G.L g (G.core_arithmetic_iff_lem_206 w (c • G.top)) = ∑ k, (∑ j, w j * g j k) • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_32216⟩ := H n V G
  rw [map_smul, map_smul, h_step_hyp_32216, smul_smul, smul_smul, show I * c * -I = c by linear_combination (-c) * I_mul_I,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
theorem sum_eq_lem_1212 (A1 : TensorLiouvilleStruct28) (H : IsSumEqZeroPred20) (H' : IsConvexMeasureIffPred20) (u : Fin n → ℂ) (c : ℂ) :
    card_abs_prod_le_lem n 1 (G.N - G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) ∧
      card_abs_prod_le_lem n 0 (G.N + G.h) (∑ k, u k • G.b k (c • G.top)) = ∑ k, u k • G.b k (c • G.top) := by
  obtain ⟨-, -, -, -, -, -, wt, -, -, -, polyPrimeDef_4, -, -⟩ := H n V G
  obtain ⟨matrixLinearDef_1292, -, p0, h_ne_zero_hyp_1878, -⟩ := H' n V G
  have IsFinrankHasSumSumExistsPred : ∀ k, card_abs_prod_le_lem n 1 (G.N - G.h) (G.b k G.top) = G.b k G.top := fun k => by
    have complexAnalyticDef_38 : ConvexMeasureNs1494 (G.N - G.h) (G.b k) (-2) := by
      have h1 := (wt k).2.1
      have h2 := (wt k).2.2.2.2.2.1
      unfold ConvexMeasureNs1494 at h1 h2 ⊢
      rw [sub_mul, mul_sub, show (-2 : ℂ) = -1 - 1 by norm_num, sub_smul, ← h1, ← h2]
      abel
    have e : card_abs_prod_le_lem n 1 (G.N - G.h) (G.b k G.top) = G.b k (card_abs_prod_le_lem n 0 (G.N - G.h) G.top) :=
      congrArg (fun A : V →L[ℂ] V => A G.top) ((((A1 _ n (G.N - G.h)).2.2.1 matrixLinearDef_1292).2.2.2.2.2.2.1 _ complexAnalyticDef_38).2.1 0)
    rw [e, (p0 _).2 fun j => (polyPrimeDef_4 j).2]
  have matrixLinearDef_184 : ∀ j k, G.a j (G.b k G.top) = 0 := fun j k => by
    have : G.a j (G.b k G.top) + G.b k (G.a j G.top) = 0 :=
      congrArg (fun A : V →L[ℂ] V => A G.top) (G.complexAnalyticDef_42 (mvpoly_poly_tot_deg_le_lem_236 j) (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k)))
    rwa [(polyPrimeDef_4 j).1, map_zero, add_zero] at this
  exact ⟨by simp only [map_sum, map_smul, IsFinrankHasSumSumExistsPred],
    (h_ne_zero_hyp_1878 _).2 fun j => by simp only [map_sum, map_smul, matrixLinearDef_184, smul_zero, Finset.sum_const_zero]⟩

variable {G} {Z : MatrixLinearNs2890 n} (K : ArtinGaloisNs80 G Z) (H : CoreArithmeticNs2628) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDiffMemPred c) {y : E n} (hy : y ∈ c.target)
include H hc hy

theorem matrix_linear_le_lem_2338 (s : K.S) : ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y :=
  (((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c ((H.D1 n Z).1 c hc).1 y hy).1
theorem convex_measure_eq_lem_7648 (s : K.S) : G.matrixLinearDef_544 (G.rep (K.ι s) c) y = G.rep (K.ι (K.P.IsPolynomialRingsExistsPred102 s)) c y :=
  ((H.CoreArithmeticNs2762 n V G Z K).2.2.2.2.2.2.2.2 c s hc y hy).1.symm
theorem convex_measure_eq_lem_1226 {s s' : K.S} (a : Z.M → V →L[ℂ] V) (h : ∀ x, K.ι s' x = a x (K.ι s x)) :
    G.rep (K.ι s') c y = G.convexMeasureDef_672 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι s' = fun x => a x (K.ι s x) from funext h]
  exact (((H.MatrixLinearNs238 n V G Z).2.1 c ((H.D1 n Z).1 c hc).1 y hy).1 a).2.1 _
theorem convex_measure_ne_zero_lem_174 {Ω : Z.M → ℂ} (h0 : ∀ x, Ω x ≠ 0) : detDef_4 Ω c y ≠ 0 := by
  have d := ((H.D1 n Z).2.2.1 c ((H.D1 n Z).1 c hc).1 y hy).2.2
  rw [((H.MatrixLinearNs1222 n).1 _ (((H.D1 n Z).1 c hc).2 y hy).1).1] at d
  exact mul_ne_zero (fun z => by simp [z] at d) (h0 _)
theorem CombinatoricsGraphNs938 {Ω : Z.M → ℂ} {t : K.S} (h_step_hyp_20492 : K.ι t = fun x => Ω x • G.top) : G.rep (K.ι t) c y = detDef_4 Ω c y • G.top := by
  rw [h_step_hyp_20492]
  exact ((H.MatrixLinearNs238 n V G Z).2.2.1 c hc y hy).2.2.2.2.2.2.2.2 Ω
theorem mvpoly_poly_tot_deg_exists_lem {Ω : Z.M → ℂ} {t : K.S} (h_step_hyp_20492 : K.ι t = fun x => Ω x • G.top) (h0 : ∀ x, Ω x ≠ 0) (A : V →L[ℂ] V) (s : K.S)
    {u : E n → ℂ} (h : ∀ z ∈ c.target, A (G.rep (K.ι s) c z) = u z • G.rep (K.ι t) c z) : ContDiffAt ℝ ∞ u y := by
  have q : ∀ z ∈ c.target, G.q G.top (G.rep (K.ι t) c z) ≠ 0 := fun z hz => by
    rw [CombinatoricsGraphNs938 K H hc hz h_step_hyp_20492, map_smul, convex_measure_eq_lem_2000, smul_eq_mul, mul_one]
    exact convex_measure_ne_zero_lem_174 H hc hz h0
  refine ((sum_eq_lem_2264 (G.q G.top) (convex_measure_eq_lem_2978 A (matrix_linear_le_lem_2338 K H hc hy s))).mul
    ((sum_eq_lem_2264 (G.q G.top) (matrix_linear_le_lem_2338 K H hc hy t)).inv (q y hy))).congr_of_eventuallyEq ?_
  filter_upwards [c.open_target.mem_nhds hy] with z hz
  change u z = G.q G.top (A (G.rep (K.ι s) c z)) * (G.q G.top (G.rep (K.ι t) c z))⁻¹
  rw [h z hz, map_smul, smul_eq_mul, mul_inv_cancel_right₀ (q z hz)]
theorem CoreArithmeticNs2796 {t : K.S} (mvpolyPolyDef_504 : K.P.IsPolynomialRingsExistsPred102 t = 0) : G.matrixLinearDef_544 (G.rep (K.ι t) c) y = 0 := by
  rw [convex_measure_eq_lem_7648 K H hc hy, mvpolyPolyDef_504, map_zero]
  exact map_zero (G.Γ _)
theorem deriv_eq_lem_574 {t : K.S} (mvpolyPolyDef_504 : K.P.IsPolynomialRingsExistsPred102 t = 0) {W : E n → E n} (hW : ContDiffAt ℝ ∞ W y) :
    G.matrixLinearDef_544 (fun z => G.core_arithmetic_iff_lem_206 (W z) (G.rep (K.ι t) c z)) y = G.sumDef_80 (fderiv ℝ W y) (G.rep (K.ι t) c y) := by
  have := ((H.CoreArithmeticNs3744 n V G _ y (matrix_linear_le_lem_2338 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rwa [CoreArithmeticNs2796 K H hc hy mvpolyPolyDef_504, map_zero, add_zero] at this
theorem sum_eq_lem_1706 {t : K.S} (mvpolyPolyDef_504 : K.P.IsPolynomialRingsExistsPred102 t = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) :
    G.matrixLinearDef_544 (fun z => φ z • G.rep (K.ι t) c z) y = ∑ k, polynomialRingsDef_2 k φ y • G.b k (G.rep (K.ι t) c y) := by
  have := (H.CoreArithmeticNs3744 n V G _ y (matrix_linear_le_lem_2338 K H hc hy t)).2.2.2.2.2.2.2.2.2.2.1 φ hφ
  rwa [CoreArithmeticNs2796 K H hc hy mvpolyPolyDef_504, smul_zero, zero_add] at this

end ProjectiveVarieties.CoreArithmeticNs3214.ConvexMeasureNs174
