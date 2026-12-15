import Proofs.MatrixLinear.CoreArithmeticNs3214CoreArithmeticExists
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1878
variable {n r : ℕ}

theorem matrix_linear_eq_lem_270 (y : Fin r → E n) (i : Fin r) : poly_tot_deg_mem_of_mvpoly_lem (core_arithmetic_exists_of_log_surj_lem y) i = y i := by
  funext j; simp only [poly_tot_deg_mem_of_mvpoly_lem, core_arithmetic_exists_of_log_surj_lem, Equiv.symm_apply_apply]
theorem matrix_linear_eq_lem_10410 (y : E (r * n)) : core_arithmetic_exists_of_log_surj_lem (fun i => poly_tot_deg_mem_of_mvpoly_lem y i) = y := by
  funext a; simp only [poly_tot_deg_mem_of_mvpoly_lem, core_arithmetic_exists_of_log_surj_lem, Prod.mk.eta, Equiv.apply_symm_apply]
theorem matrix_linear_eq_lem_9592 (i i' : Fin r) (j : Fin n) (c : ℂ) :
    poly_tot_deg_mem_of_mvpoly_lem (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [poly_tot_deg_mem_of_mvpoly_lem, Pi.single_apply, h]

def artinGaloisDef_1108 (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => core_arithmetic_exists_of_log_surj_lem fun i => f i (poly_tot_deg_mem_of_mvpoly_lem z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def contDef_4 (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def contDef_50 : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def core_arithmetic_eq_lem_17920 (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := contDef_50 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L contDef_4 𝕜 i
theorem diff_deriv_eq_lem_2 (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : core_arithmetic_eq_lem_17920 A w = core_arithmetic_exists_of_log_surj_lem fun i => A i (poly_tot_deg_mem_of_mvpoly_lem w i) := rfl
theorem deriv_eq_of_diff_lem_86 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (poly_tot_deg_mem_of_mvpoly_lem z i)) :
    HasFDerivAt (artinGaloisDef_1108 f) (core_arithmetic_eq_lem_17920 fun i => fderiv 𝕜 (f i) (poly_tot_deg_mem_of_mvpoly_lem z i)) z :=
  (contDef_50 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (contDef_4 𝕜 i).hasFDerivAt)
theorem matrix_linear_eq_lem_6918 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (poly_tot_deg_mem_of_mvpoly_lem z i)) : ContDiffAt 𝕜 ∞ (artinGaloisDef_1108 f) z :=
  (contDef_50 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (contDef_4 𝕜 i).contDiff.contDiffAt)
theorem cont_eq_lem_286 (A B : Fin r → E n →L[𝕜] E n) : core_arithmetic_eq_lem_17920 A ∘L core_arithmetic_eq_lem_17920 B = core_arithmetic_eq_lem_17920 fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, diff_deriv_eq_lem_2, matrix_linear_eq_lem_270]
end

theorem cont_eq_lem_238 (A : Fin r → E n →L[ℝ] E n) : norm_sum_le_lem (core_arithmetic_eq_lem_17920 A) = core_arithmetic_eq_lem_17920 fun i => norm_sum_le_lem (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def matrix_linear_eq_lem_2540 : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def IsMvpolyPolyCardExistsPred10 (g : Fin r → CoreArithmeticNs1920 n) : CoreArithmeticNs1920 (r * n) := (blockDiagonal g).submatrix matrix_linear_eq_lem_2540 matrix_linear_eq_lem_2540
theorem matrix_linear_eq_lem_12218 (g : Fin r → CoreArithmeticNs1920 n) (i i' : Fin r) (j j' : Fin n) :
    IsMvpolyPolyCardExistsPred10 g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [IsMvpolyPolyCardExistsPred10, matrix_linear_eq_lem_2540, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem matrix_linear_eq_lem_14120 (A : Fin r → E n →L[ℝ] E n) : matrix_linear_eq_lem_128 (core_arithmetic_eq_lem_17920 A) = IsMvpolyPolyCardExistsPred10 fun i => matrix_linear_eq_lem_128 (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [matrix_linear_eq_lem_12218]
  show poly_tot_deg_mem_of_mvpoly_lem (core_arithmetic_eq_lem_17920 A (Pi.single _ 1)) i j = _
  rw [diff_deriv_eq_lem_2, matrix_linear_eq_lem_270, matrix_linear_eq_lem_9592]
  by_cases h : i = i' <;> simp [h, matrix_linear_eq_lem_128]
theorem sum_eq_lem_134 (A : Fin r → E n →L[ℝ] E n) (g : Fin r → CoreArithmeticNs1920 n) : pull (core_arithmetic_eq_lem_17920 A) (IsMvpolyPolyCardExistsPred10 g) = IsMvpolyPolyCardExistsPred10 fun i => pull (A i) (g i) := by
  unfold pull
  rw [matrix_linear_eq_lem_14120]
  unfold IsMvpolyPolyCardExistsPred10
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem sum_eq_lem_2194 (g : Fin r → CoreArithmeticNs1920 n) (w v : E (r * n)) : w ⬝ᵥ IsMvpolyPolyCardExistsPred10 g *ᵥ v = ∑ i, poly_tot_deg_mem_of_mvpoly_lem w i ⬝ᵥ g i *ᵥ poly_tot_deg_mem_of_mvpoly_lem v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [matrix_linear_eq_lem_12218, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem sum_eq_lem_1936 (g : Fin r → CoreArithmeticNs1920 n) (w : E (r * n)) : convexMeasureDef_628 (IsMvpolyPolyCardExistsPred10 g) w = ∑ i, convexMeasureDef_628 (g i) (poly_tot_deg_mem_of_mvpoly_lem w i) := by
  unfold convexMeasureDef_628
  rw [sum_eq_lem_2194, Complex.re_sum]
  rfl
theorem matrix_linear_eq_lem_13334 {g : Fin r → CoreArithmeticNs1920 n} (h : ∀ i, (g i).PosDef) : (IsMvpolyPolyCardExistsPred10 g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold IsMvpolyPolyCardExistsPred10 IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [sum_eq_lem_2194]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (poly_tot_deg_mem_of_mvpoly_lem x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := poly_tot_deg_mem_of_mvpoly_lem x i) fun e => ha (congrFun e j)⟩

def matrixLinearDef_1192 : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := core_arithmetic_exists_of_log_surj_lem
  invFun y := fun i => poly_tot_deg_mem_of_mvpoly_lem y i
  left_inv y := funext (matrix_linear_eq_lem_270 y)
  right_inv := matrix_linear_eq_lem_10410
  continuous_toFun := (contDef_50 ℂ).continuous
  continuous_invFun := continuous_pi fun i => (contDef_4 ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def TensorLiouvilleNs122 (c : Fin r → ComplexAnalyticNs64 n X) (c' : ComplexAnalyticNs64 (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = core_arithmetic_exists_of_log_surj_lem fun i => c i (π y i)
def mk (c : Fin r → ComplexAnalyticNs64 n X) : ComplexAnalyticNs64 (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph matrixLinearDef_1192)
theorem matrix_linear_iff_lem_1246 (c : Fin r → ComplexAnalyticNs64 n X) : TensorLiouvilleNs122 π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → ComplexAnalyticNs64 n X} {c' d' : ComplexAnalyticNs64 (r * n) Y} {y : Y}
theorem TensorLiouvilleNs122.convex_measure_mem_lem_12 (h : TensorLiouvilleNs122 π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem TensorLiouvilleNs122.at (h : TensorLiouvilleNs122 π c c') (hy : y ∈ c'.source) (i : Fin r) : poly_tot_deg_mem_of_mvpoly_lem (c' y) i = c i (π y i) := by rw [h.2 y hy, matrix_linear_eq_lem_270]
theorem TensorLiouvilleNs122.ev (h : TensorLiouvilleNs122 π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (poly_tot_deg_mem_of_mvpoly_lem z i) := fun i =>
    ((contDef_4 ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem TensorLiouvilleNs122.polynomial_rings_prop_of_matrix_det_lem_6 (h : TensorLiouvilleNs122 π c c') (h' : TensorLiouvilleNs122 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] artinGaloisDef_1108 fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = core_arithmetic_exists_of_log_surj_lem fun i => d i ((c i).symm (poly_tot_deg_mem_of_mvpoly_lem (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg core_arithmetic_exists_of_log_surj_lem (funext fun i => by rw [h.at hx, (c i).left_inv (h.convex_measure_mem_lem_12.1 hx i)])
theorem TensorLiouvilleNs122.mvpoly_poly_eq_lem_4 (h : TensorLiouvilleNs122 π c c') (h' : TensorLiouvilleNs122 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ mvpoly_poly_eq_lem_4 c' d' (c' y) = core_arithmetic_eq_lem_17920 fun i => mvpoly_poly_eq_lem_4 (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((deriv_eq_of_diff_lem_86 hd).congr_of_eventuallyEq (h.polynomial_rings_prop_of_matrix_det_lem_6 h' hy hy')).differentiableAt,
    ((deriv_eq_of_diff_lem_86 fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.polynomial_rings_prop_of_matrix_det_lem_6 h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (matrix_linear_mem_lem_1498 : ∀ y, TensorLiouvilleNs122 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : TensorLiouvilleNs122 π c c') (hc : ∀ i, IsDiffMemPred (c i))
include matrix_linear_mem_lem_1498 h hc
theorem artin_galois_prop_lem_1672 : IsDiffMemPred c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.convex_measure_mem_lem_12.1 hx.1 i, (matrix_linear_mem_lem_1498 x₀).convex_measure_mem_lem_12.1 hx.2 i⟩
  ⟨(h.mvpoly_poly_eq_lem_4 (matrix_linear_mem_lem_1498 x₀) hx.1 hx.2 fun i => (q i).1).1, ((matrix_linear_mem_lem_1498 x₀).mvpoly_poly_eq_lem_4 h hx.2 hx.1 fun i => (q i).2).1⟩
theorem matrix_linear_eq_lem_10656 (hy : y ∈ c'.source) : toP c' (c' y) = core_arithmetic_eq_lem_17920 (fun i => toP (c i) (c i (π y i))) ∧
    convexMeasureDef_260 c' (c' y) = core_arithmetic_eq_lem_17920 fun i => convexMeasureDef_260 (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.convex_measure_mem_lem_12.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.convex_measure_mem_lem_12.1 hy i)
  simp only [toP, convexMeasureDef_260, c'.left_inv hy, e]
  exact ⟨(h.mvpoly_poly_eq_lem_4 (matrix_linear_mem_lem_1498 y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((matrix_linear_mem_lem_1498 y).mvpoly_poly_eq_lem_4 h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs1878
