import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs436

def matrix_linear_eq_of_mvpoly_poly_lem_4 {m : ℕ} (d : Fin m → ℝ) (ξ : Space2 m) : Space2 m := fun i => (d i : ℂ) * ξ i

lemma matrix_linear_eq_lem_1152 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space2 m) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ (matrix_linear_eq_of_mvpoly_poly_lem_4 d ξ) = ξ := by
  funext i; simp [matrix_linear_eq_of_mvpoly_poly_lem_4, hd i]

lemma matrix_linear_eq_lem_7076 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : Space2 m) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 d (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) = ξ := by
  funext i; simp [matrix_linear_eq_of_mvpoly_poly_lem_4, hd i]

lemma diff_eq_lem_2 {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (matrix_linear_eq_of_mvpoly_poly_lem_4 d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def matrixLinearDef_546 {m : ℕ} (d : Fin m → ℝ) : Space2 m →ₗ[ℝ] Space2 m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma matrix_linear_ne_zero_lem_662 {m : ℕ} (d : Fin m → ℝ) (ξ : Space2 m) : matrixLinearDef_546 d ξ = matrix_linear_eq_of_mvpoly_poly_lem_4 d ξ := by
  funext i; simp [matrixLinearDef_546, matrix_linear_eq_of_mvpoly_poly_lem_4, Complex.real_smul]

def polynomialRingsDef_1130 {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : Space2 m ≃ₜ Space2 m where
  toFun := matrix_linear_eq_of_mvpoly_poly_lem_4 d
  invFun := matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹
  left_inv := matrix_linear_eq_lem_1152 hd
  right_inv := matrix_linear_eq_lem_7076 hd
  continuous_toFun := (diff_eq_lem_2 d).continuous
  continuous_invFun := (diff_eq_lem_2 d⁻¹).continuous

def matrixDef_8 {X : Type} {m : ℕ} (U : MatrixLinearNs626 X m) (d : Fin m → ℝ) : MatrixLinearNs626 X m :=
  ⟨U.Ω, fun x => matrix_linear_eq_of_mvpoly_poly_lem_4 d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def mvpoly_poly_det_exists_lem_2 (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma mvpoly_poly_ne_zero_lem_192 {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : mvpoly_poly_det_exists_lem_2 n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [mvpoly_poly_det_exists_lem_2, hδ]

lemma mvpoly_poly_eq_lem_2438 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : Space2 m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma mvpoly_poly_eq_lem_2622 {X : Type} {m : ℕ} (U : MatrixLinearNs626 X m) (d : Fin m → ℝ) (ξ : Space2 m) :
    MvPolynomial.eval ξ (matrixDef_8 U d).Δ = MvPolynomial.eval (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) U.Δ := by
  rw [matrixDef_8, mvpoly_poly_eq_lem_2438]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [matrix_linear_eq_of_mvpoly_poly_lem_4]

lemma matrix_linear_eq_lem_7964 {X : Type} {m : ℕ} (U : MatrixLinearNs626 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : Space2 m) : (matrixDef_8 U d).abs_le_lem_6 ξ = U.abs_le_lem_6 (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) := by
  ext x
  simp only [MatrixLinearNs626.abs_le_lem_6, matrixDef_8, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, matrix_linear_eq_lem_1152 hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, matrix_linear_eq_lem_7076 hd]

lemma matrix_linear_prop_lem_980 {X : Type} [TopologicalSpace X] {m : ℕ} (U : MatrixLinearNs626 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.IsMvpolyPolyAbsNeZeroPred2) : (matrixDef_8 U d).IsMvpolyPolyAbsNeZeroPred2 := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (matrix_linear_eq_of_mvpoly_poly_lem_4 d η)) h
    rw [mvpoly_poly_eq_lem_2622, matrix_linear_eq_lem_1152 hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (matrix_linear_eq_of_mvpoly_poly_lem_4 d (U.p x)) (matrixDef_8 U d).Δ ≠ 0
    rw [mvpoly_poly_eq_lem_2622, matrix_linear_eq_lem_1152 hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (polynomialRingsDef_1130 d hd)
    have hs : {ξ | MvPolynomial.eval ξ (matrixDef_8 U d).Δ ≠ 0} =
        (polynomialRingsDef_1130 d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, mvpoly_poly_eq_lem_2622]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [matrix_linear_eq_lem_7964 U hd]
    exact h3 _

lemma matrix_linear_eq_lem_13690 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [MatrixLinearNs626.slice, matrixDef_8, matrix_linear_eq_of_mvpoly_poly_lem_4, mvpoly_poly_det_exists_lem_2, Fin.succ_ne_zero]

lemma matrix_linear_eq_lem_2194 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).p x =
      matrix_linear_eq_of_mvpoly_poly_lem_4 (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [MatrixLinearNs626.slice, matrixDef_8, matrix_linear_eq_of_mvpoly_poly_lem_4, mvpoly_poly_det_exists_lem_2, Fin.tail]

lemma mvpoly_poly_sum_eq_lem_74 {X : Type} {n : ℕ} (V : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1)) (η : Space2 n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [MatrixLinearNs626.slice]
  rw [mvpoly_poly_eq_lem_2438]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma matrix_linear_ne_zero_lem_742 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (matrix_linear_eq_of_mvpoly_poly_lem_4 (fun _ => δ) η)) h0
  rw [mvpoly_poly_sum_eq_lem_74, mvpoly_poly_eq_lem_2622] at this
  rw [mvpoly_poly_sum_eq_lem_74]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [matrix_linear_eq_of_mvpoly_poly_lem_4, mvpoly_poly_det_exists_lem_2, Fin.succ_ne_zero]
  · simp [matrix_linear_eq_of_mvpoly_poly_lem_4, mvpoly_poly_det_exists_lem_2, hδ]

lemma finrank_det_prod_ne_zero_lem {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (matrixLinearDef_546 d) = ∏ i, d i ^ 2 := by
  unfold matrixLinearDef_546
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma matrix_linear_prop_lem_2336 {X : Type} [TopologicalSpace X] {m : ℕ} (V W : MatrixLinearNs626 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_step_hyp_61992 : W.Ω = V.Ω) (hp : ∀ x, W.p x = matrix_linear_eq_of_mvpoly_poly_lem_4 d (V.p x)) {f : X → ℂ}
    (hf : V.ComplexAnalyticNs154 f) : W.ComplexAnalyticNs154 f := by
  intro O σ ⟨hO, h_cont_hyp_160, hσ⟩
  have hS : V.IsDiffOnDiffMemPred (matrix_linear_eq_of_mvpoly_poly_lem_4 d ⁻¹' O) (σ ∘ matrix_linear_eq_of_mvpoly_poly_lem_4 d) := by
    refine ⟨hO.preimage (diff_eq_lem_2 d).continuous,
      h_cont_hyp_160.comp (diff_eq_lem_2 d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨h_step_hyp_61992 ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹) h2
    simpa [Function.comp, matrix_linear_eq_lem_1152 hd] using h3
  have h := (hf _ _ hS).comp (diff_eq_lem_2 d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, matrix_linear_eq_lem_7076 hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, matrix_linear_eq_lem_7076 hd]

lemma det_abs_eq_lem_6 {X : Type} {m : ℕ} (V W : MatrixLinearNs626 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_step_hyp_61992 : W.Ω = V.Ω) (hp : ∀ x, W.p x = matrix_linear_eq_of_mvpoly_poly_lem_4 d (V.p x)) (g : X → ℝ≥0∞) :
    W.mass_2 g = ENNReal.ofReal |(LinearMap.det (matrixLinearDef_546 d⁻¹))⁻¹| * V.mass_2 g := by
  have h_step_hyp_26934 : ∀ ξ, W.abs_le_lem_6 ξ = V.abs_le_lem_6 (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [MatrixLinearNs626.abs_le_lem_6, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h_step_hyp_61992, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, matrix_linear_eq_lem_1152 hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, matrix_linear_eq_lem_7076 hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (matrixLinearDef_546 d⁻¹) ≠ 0 := by
    rw [finrank_det_prod_ne_zero_lem]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : Space2 m → ℝ≥0∞ := fun η => ∑' x : V.abs_le_lem_6 η, g x with hΦ
  have h1 : W.mass_2 g = ∫⁻ ξ, Φ (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) := by
    unfold MatrixLinearNs626.mass_2; congr 1; funext ξ; rw [h_step_hyp_26934 ξ]
  have h2 : ∫⁻ ξ, Φ (matrix_linear_eq_of_mvpoly_poly_lem_4 d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (polynomialRingsDef_1130 d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (polynomialRingsDef_1130 d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (polynomialRingsDef_1130 d⁻¹ hd').toMeasurableEquiv (volume : Measure (Space2 m)) =
      Measure.map (matrixLinearDef_546 d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ diff_det_eq_of_matrix_lem_6, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma det_eq_lem_360 (n : ℕ) (δ : ℝ) :
    LinearMap.det (matrixLinearDef_546 (mvpoly_poly_det_exists_lem_2 n δ)⁻¹) = LinearMap.det (matrixLinearDef_546 (fun _ : Fin n => δ)⁻¹) := by
  rw [finrank_det_prod_ne_zero_lem, finrank_det_prod_ne_zero_lem, Fin.prod_univ_succ]
  simp [mvpoly_poly_det_exists_lem_2]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma matrix_linear_le_of_cont_tendsto_lem (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X m} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.mass_2 H ≤ liminf (fun j => U.mass_2 (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, h_sum_hyp_258⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have h_mem_hyp_4022 : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have h_le_hyp_6318 : Measurable (U.Ω.domRestrict H) := by
    rw [h_mem_hyp_4022]; exact Measurable.liminf hmeas
  rw [(h_sum_hyp_258 H h_le_hyp_6318).2]
  have hj : ∀ j, U.mass_2 (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (h_sum_hyp_258 _ (hmeas j)).2
  simp_rw [hj]
  have h_eq_hyp_9734 : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := h_mem_hyp_4022
  rw [h_eq_hyp_9734]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma matrix_linear_eq_zero_of_cont_norm_lem_2 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X m} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.mass_2 (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, h_sum_hyp_258⟩ := hμ
  have matrix_linear_mem_lem_2216 : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := matrix_linear_mem_lem_2216.domRestrict
  rw [(h_sum_hyp_258 _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma fin_place_log_sum_exists_lem_2 {Y : Type} {k : ℕ} (V : MatrixLinearNs626 Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.mass_2 g ≤ V.mass_2 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma matrix_linear_eq_lem_2422 {Y : Type} {k : ℕ} (V : MatrixLinearNs626 Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.mass_2 (fun x => a * g x) = a * V.mass_2 g := by
  unfold MatrixLinearNs626.mass_2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end MatrixLinearNs436

namespace MatrixLinearNs436

variable {X : Type} [TopologicalSpace X]

lemma lin_indep_det_exists_of_matrix_lem {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (matrixLinearDef_546 d) ≠ 0 := by
  have h : matrixLinearDef_546 d ∘ₗ matrixLinearDef_546 d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [matrix_linear_ne_zero_lem_662, matrix_linear_eq_lem_7076 hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma polynomial_rings_le_lem_1180 {k : ℕ} (v : Space2 k) : 0 ≤ matrixNormSumDef v := Finset.sum_nonneg fun _ _ => by positivity

lemma mvpoly_poly_eq_lem_996 (l : CoreArithmeticNs134) {k : ℕ} {U : MatrixLinearNs626 X k} (hU : U.IsMvpolyPolyAbsNeZeroPred2) : U.MatrixLinearNs220 U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.matrix_linear_prop_of_norm_lem_16 k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.matrix_linear_prop_of_norm_lem_16 k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + matrixNormSumDef (U.p x) := by
      simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [polynomial_rings_le_lem_1180 (U.p x)], by rw [h]; rfl⟩

def absDef_16 {n : ℕ} (δ : ℝ) (ξ : Space2 (n + 1)) : ℝ := ((1 + matrixNormSumDef (matrix_linear_eq_of_mvpoly_poly_lem_4 (mvpoly_poly_det_exists_lem_2 n δ) ξ)) ^ 2)⁻¹

lemma cont_eq_lem_174 (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => mvpoly_poly_det_exists_lem_2 n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [mvpoly_poly_det_exists_lem_2] using continuous_const
  · simpa [mvpoly_poly_det_exists_lem_2] using continuous_id'

lemma cont_norm_eq_lem_6 (n : ℕ) : Continuous fun q : ℝ × Space2 (n + 1) => absDef_16 q.1 q.2 := by
  unfold absDef_16 matrixNormSumDef matrix_linear_eq_of_mvpoly_poly_lem_4
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((cont_eq_lem_174 n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma matrix_linear_eq_lem_7710 {n : ℕ} (ξ : Space2 (n + 1)) : absDef_16 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold absDef_16 matrixNormSumDef matrix_linear_eq_of_mvpoly_poly_lem_4
  simp [Fin.sum_univ_succ, mvpoly_poly_det_exists_lem_2]

lemma matrix_linear_eq_lem_582 {n : ℕ} (ξ : Space2 (n + 1)) : absDef_16 1 ξ = ((1 + matrixNormSumDef ξ) ^ 2)⁻¹ := by
  have : matrix_linear_eq_of_mvpoly_poly_lem_4 (mvpoly_poly_det_exists_lem_2 n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [matrix_linear_eq_of_mvpoly_poly_lem_4, mvpoly_poly_det_exists_lem_2]
  rw [absDef_16, this]

lemma matrix_linear_le_lem_1454 {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : Space2 (n + 1)) : absDef_16 1 ξ ≤ absDef_16 δ ξ := by
  rw [matrix_linear_eq_lem_582]; unfold absDef_16
  have hle : matrixNormSumDef (matrix_linear_eq_of_mvpoly_poly_lem_4 (mvpoly_poly_det_exists_lem_2 n δ) ξ) ≤ matrixNormSumDef ξ := by
    unfold matrixNormSumDef matrix_linear_eq_of_mvpoly_poly_lem_4
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |mvpoly_poly_det_exists_lem_2 n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [mvpoly_poly_det_exists_lem_2]
      · simp [mvpoly_poly_det_exists_lem_2, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |mvpoly_poly_det_exists_lem_2 n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (mvpoly_poly_det_exists_lem_2 n δ i)]
    nlinarith
  have := polynomial_rings_le_lem_1180 (matrix_linear_eq_of_mvpoly_poly_lem_4 (mvpoly_poly_det_exists_lem_2 n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma sqrt_lt_lem_10 {n : ℕ} (δ : ℝ) (ξ : Space2 (n + 1)) : 0 < absDef_16 δ ξ := by
  unfold absDef_16; have := polynomial_rings_le_lem_1180 (matrix_linear_eq_of_mvpoly_poly_lem_4 (mvpoly_poly_det_exists_lem_2 n δ) ξ)
  positivity

lemma matrix_linear_eq_lem_1530 {Y : Type} {k : ℕ} (V : MatrixLinearNs626 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.convexMeasureDef_24 g 0 m x = ENNReal.ofReal (((1 + matrixNormSumDef (V.p x)) ^ m)⁻¹) := by
  unfold MatrixLinearNs626.convexMeasureDef_24
  have := polynomial_rings_le_lem_1180 (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma matrix_linear_le_lem_24 {Y : Type} {k : ℕ} (V : MatrixLinearNs626 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.convexMeasureDef_24 g 0 m x ≤ 1 := by
  rw [matrix_linear_eq_lem_1530]
  have := polynomial_rings_le_lem_1180 (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma norm_eq_lem_108 (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma log_exp_exists_lem_6 {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma matrix_linear_eq_lem_192 (x : ArtinGaloisDefsNs) {n : ℕ} {U : MatrixLinearNs626 X (n + 1)} (t : ℂ) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).matrix_linear_eventually_lem_2 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.ComplexAnalyticNs154 F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.mass_2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * absDef_16 δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, core_arithmetic_eq_zero_lem_46, hfm⟩ := hf
  have h_step_hyp_15260 : (U.slice (Pi.single 0 t)).mass_2 (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + matrixNormSumDef (Pi.single 0 t : Space2 (n + 1))) *
    (U.slice (Pi.single 0 t)).mass_2 (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h_step_hyp_15260.ne
  intro δ hδ hδ1
  have hd : ∀ i, mvpoly_poly_det_exists_lem_2 n δ i ≠ 0 := mvpoly_poly_ne_zero_lem_192 hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).IsMvpolyPolyAbsNeZeroPred2 := matrix_linear_prop_lem_980 U hd hU
  have h_ne_zero_hyp_644 : ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := matrix_linear_ne_zero_lem_742 U t hδ.ne' hΔ
  have hmem : f ∈ ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).submoduleDef_2
      (((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).convexMeasureDef_24 (fun i : Empty => i.elim) 0 1) := by
    refine ⟨matrix_linear_prop_lem_2336 _ _ hd' (matrix_linear_eq_lem_13690 U t δ) (matrix_linear_eq_lem_2194 U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact core_arithmetic_eq_zero_lem_46 x (by rwa [matrix_linear_eq_lem_13690] at hx)
    · rw [det_abs_eq_lem_6 (U.slice (Pi.single 0 t)) _ hd' (matrix_linear_eq_lem_13690 U t δ) (matrix_linear_eq_lem_2194 U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (fin_place_log_sum_exists_lem_2 _ fun x _ => ?_) h_step_hyp_15260)
      calc ‖f x‖ₑ ^ 2 *
            ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).convexMeasureDef_24 (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact matrix_linear_le_lem_24 _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, h_norm_lt_hyp_86, h_step_hyp_11026⟩ := hC X (matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs h_ne_zero_hyp_644 (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact matrix_linear_prop_lem_2336 (matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)) U (d := (mvpoly_poly_det_exists_lem_2 n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (matrix_linear_eq_lem_1152 hd _).symm) hF.1
  · intro x hx; exact h_norm_lt_hyp_86 (by rwa [matrix_linear_eq_lem_13690])
  · rw [det_abs_eq_lem_6 U (matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)) hd rfl (fun x => rfl),
      det_abs_eq_lem_6 (U.slice (Pi.single 0 t)) _ hd' (matrix_linear_eq_lem_13690 U t δ) (matrix_linear_eq_lem_2194 U t δ), det_eq_lem_360] at h_step_hyp_11026
    have h_le_hyp_5262 : ENNReal.ofReal |(LinearMap.det (matrixLinearDef_546 (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (lin_indep_det_exists_of_matrix_lem fun i => inv_ne_zero (hd' i)))
    have hint : U.mass_2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * absDef_16 δ (U.p x))) =
        U.mass_2 (fun x => ‖F x‖ₑ ^ 2 *
          (matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).convexMeasureDef_24 (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [matrix_linear_eq_lem_1530, norm_eq_lem_108]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right h_le_hyp_5262 ENNReal.ofReal_ne_top).1 (h_step_hyp_11026.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine fin_place_log_sum_exists_lem_2 _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((matrixDef_8 U (mvpoly_poly_det_exists_lem_2 n δ)).slice (Pi.single 0 t)).convexMeasureDef_24 (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact matrix_linear_le_lem_24 _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma ideal_exists_of_prime_lem : IsLinearRecurrenceEqPred36 := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, core_arithmetic_exists_lem_630⟩ := matrix_linear_eq_lem_192 x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose MatrixLinearNs2412 h_eq_hyp_198 hF0 h_norm_lt_hyp_86 h_eq_hyp_1120 using fun k : ℕ => core_arithmetic_exists_lem_630 _ (hδ k).1 (hδ k).2
  have h_cont_hyp_198 : ContinuousOn U.p U.Ω := (l.deriv_sum_eq_of_analytic_lem _ X U hU).1
  have h_cont_hyp_66 : ∀ δ, ContinuousOn (fun x => absDef_16 δ (U.p x)) U.Ω := fun δ =>
    ((cont_norm_eq_lem_6 n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn h_cont_hyp_198
  let φ : X → ℝ := (2 : ℝ) • U.α
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs φ := Submodule.smul_mem _ _ (Submodule.subset_span (mvpoly_poly_eq_lem_996 l hU))
  obtain ⟨hfin, -⟩ := (l.val_fld_2340 _ X U hU).2 φ h_eq_hyp_1204
  have matrix_linear_eq_lem_5150 : ∀ x, Real.exp (-φ x) = absDef_16 1 (U.p x) := fun x => by
    have := polynomial_rings_le_lem_1180 (U.p x)
    rw [matrix_linear_eq_lem_582]
    exact log_exp_exists_lem_6 (by positivity)
  have h_cont_hyp_174 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [matrix_linear_eq_lem_5150]; exact ENNReal.continuous_ofReal.comp_continuousOn (h_cont_hyp_66 1)
  have h_submodule_mem_hyp_22 : ∀ v ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ), v ∈ U.matrix_linear_eventually_lem_2 φ := by
    intro v core_arithmetic_eq_lem_15176
    have h1 := (l.mass _ X U hU).2.1 _ h_cont_hyp_174
    have h2 : v ∈ (Submodule.span ℂ (U.submoduleDef_2 fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := core_arithmetic_eq_lem_15176
    rw [h1] at h2; exact h2
  have h_step_hyp_11332 : ∀ F : X → ℂ, U.mass_2 (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.mass_2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * absDef_16 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [matrix_linear_eq_lem_5150, norm_eq_lem_108]
  have h_val_hyp_138 : ∀ (k : ℕ) (F : X → ℂ), U.mass_2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * absDef_16 1 (U.p x))) ≤
      U.mass_2 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * absDef_16 (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    fin_place_log_sum_exists_lem_2 _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (matrix_linear_le_lem_1454 (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have h_le_hyp_1532 : ∀ k, MatrixLinearNs2412 k ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) := fun k =>
    Submodule.subset_span ⟨h_eq_hyp_198 k, hF0 k, by
      rw [h_step_hyp_11332]; exact lt_of_le_of_lt ((h_val_hyp_138 k _).trans (h_eq_hyp_1120 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have h_step_hyp_18880 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have h_mem_hyp_394 : ∀ c, G c ∈ U.matrix_linear_eventually_lem_2 φ := fun c => h_step_hyp_18880 c ▸ h_submodule_mem_hyp_22 _ (B.equivFun.symm c).2
  have h_cont_hyp_216 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.deriv_sum_eq_of_analytic_lem _ X U hU).2.2.2.2.2.1 _ (h_mem_hyp_394 c).1
  have h_ne_zero_hyp_1812 : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have h_cont_hyp_210 : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * absDef_16 δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((h_cont_hyp_216 c).norm.pow 2).mul (h_cont_hyp_66 δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ :=
    fun k => B.equivFun ⟨MatrixLinearNs2412 k, h_le_hyp_1532 k⟩
  have h_le_hyp_14450 : ∀ k, G (cF k) = MatrixLinearNs2412 k := by intro k; rw [h_step_hyp_18880]; simp [cF]
  let coreArithmeticDef_1512 : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.mass_2 fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * absDef_16 1 (U.p x))
  have h_step_hyp_33516 : ∀ k, coreArithmeticDef_1512 (cF k) ≤ K := fun k => by
    simp only [coreArithmeticDef_1512]; rw [h_le_hyp_14450]; exact (h_val_hyp_138 k _).trans (h_eq_hyp_1120 k)
  have h_step_hyp_20344 : ∀ (r : ℝ) c, coreArithmeticDef_1512 ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * coreArithmeticDef_1512 c := by
    intro r c
    simp only [coreArithmeticDef_1512]
    rw [← matrix_linear_eq_lem_2422 _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have h_inj_hyp_232 : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (h_mem_hyp_394 c).2.1 x hx
    rw [h_step_hyp_18880] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ) 1, ENNReal.ofReal lam ≤ coreArithmeticDef_1512 u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have h_integral_hyp_32 := matrix_linear_le_of_cont_tendsto_lem l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * absDef_16 1 (U.p x)))
      (fun j => h_cont_hyp_210 _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * absDef_16 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_ne_zero_hyp_1812 x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : coreArithmeticDef_1512 u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine h_integral_hyp_32.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := h_inj_hyp_232 u0 (matrix_linear_eq_zero_of_cont_norm_lem_2 l hU (G u0) (fun x => absDef_16 1 (U.p x)) (h_cont_hyp_216 u0) (h_cont_hyp_66 1)
      (fun x _ => sqrt_lt_lem_10 _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, val_fld_4140, h_zmod_mem_hyp_2⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (h_zmod_mem_hyp_2 _ hu).trans_eq (h_step_hyp_20344 _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact h_step_hyp_33516 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ val_fld_4140]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall supp_coeff_le_of_mvpoly_poly_lem_80
  refine ⟨G c0, ⟨(h_mem_hyp_394 c0).1, (h_mem_hyp_394 c0).2.1, ?_⟩, ?_⟩
  · have h_step_hyp_50768 : ∀ ξ : Space2 (n + 1), Tendsto (fun j => absDef_16 (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (absDef_16 0 ξ)) := fun ξ =>
      (((cont_norm_eq_lem_6 n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have h_integral_hyp_32 := matrix_linear_le_of_cont_tendsto_lem l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * absDef_16 (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => h_cont_hyp_210 _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * absDef_16 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_ne_zero_hyp_1812 x).tendsto c0).comp hlim).norm.pow 2).mul (h_step_hyp_50768 (U.p x))))
    have hle : U.mass_2 (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * absDef_16 0 (U.p x))) ≤ K :=
      h_integral_hyp_32.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [h_le_hyp_14450]; exact h_eq_hyp_1120 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [matrix_linear_eq_lem_7710, ← norm_eq_lem_108, log_exp_exists_lem_6 (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((h_ne_zero_hyp_1812 x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [h_le_hyp_14450]; exact h_norm_lt_hyp_86 _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end MatrixLinearNs436

theorem MatrixLinearNs436 : IsLinearRecurrenceEqPred36 := by
  open MatrixLinearNs436 in exact ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
