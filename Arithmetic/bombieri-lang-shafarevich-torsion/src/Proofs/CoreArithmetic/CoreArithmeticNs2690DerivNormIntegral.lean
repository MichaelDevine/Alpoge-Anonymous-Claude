import Proofs.MatrixLinear.CoreArithmeticNs1878MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs3214Hat
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2690
open CoreArithmeticNs1878
variable {n r : ℕ} {Z Y : MatrixLinearNs2890 (r * n)} {X : MatrixLinearNs2890 n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem deriv_norm_integral_le_lem_2 (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem artin_galois_eq_lem_88 (c : ComplexAnalyticNs64 (r * n) Z.M) (c' : Fin r → ComplexAnalyticNs64 n X.M) :
    core_arithmetic_eq_lem_236 (up π ψ) c (mk π c') = fun y => core_arithmetic_exists_of_log_surj_lem fun i => matrixLinearDef_1486 (ψ i) c (c' i) y :=
  funext fun y => congrArg core_arithmetic_exists_of_log_surj_lem (funext fun i => congrArg (c' i) (deriv_norm_integral_le_lem_2 π ψ (c.symm y) i))
theorem convex_measure_mem_lem_12 {c' : Fin r → ComplexAnalyticNs64 n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (matrix_linear_iff_lem_1246 π c').convex_measure_mem_lem_12.2 fun i => by rw [deriv_norm_integral_le_lem_2]; exact h i
theorem log_height_finrank_le_lem {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, IsMatrixLinearEventuallyPred26 (f i) y) : IsMatrixLinearEventuallyPred26 (fun y => core_arithmetic_exists_of_log_surj_lem fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (contDef_50 ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : PolynomialRingsNs32) (hp : SumStruct10 X Y π) {F : Z.M → ℂ} (o : IsPolynomialRingsEqPred4 (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → ComplexAnalyticNs64 n X.M) c' (W : Fin r → E n → E n) y, IsAbsMemPred26 π c c' → (∀ i, ConvexMeasureNs16 ν (c i) (W i) (π y i)) →
      ConvexMeasureNs16 ν' c' (fun z => core_arithmetic_exists_of_log_surj_lem fun i => W i (poly_tot_deg_mem_of_mvpoly_lem z i)) y) (R : IsDerivExistsPred4 ψ μ ν) : PolynomialRingsNs958 (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => core_arithmetic_exists_of_log_surj_lem fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (matrix_linear_iff_lem_1246 π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have sqrtNormIntegralDef := h c' _ W' (up π ψ z) (matrix_linear_iff_lem_1246 π c') fun i => by rw [deriv_norm_integral_le_lem_2]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, sqrtNormIntegralDef.1, l.2.1, sqrtNormIntegralDef.2.1⟩
  refine ⟨c, _, W, _, l, sqrtNormIntegralDef, ((ArtinGaloisNs94.matrix_linear_mem_lem_1368 l.2.1 ?_).eventually_nhds.and (log_height_finrank_le_lem q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [ArtinGaloisNs94.matrix_linear_eventually_of_cont_lem o.1 p] with x a
  have d := ((ArtinGaloisNs94.abelian_heights_lt_lem_46 C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, matrixLinearDef_1486 (ψ i) c (c' i) = contDef_4 ℝ i ∘ core_arithmetic_eq_lem_236 (up π ψ) c (mk π c') := fun i => by
    rw [artin_galois_eq_lem_88]; exact funext fun y => (matrix_linear_eq_lem_270 (fun i => matrixLinearDef_1486 (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (matrixLinearDef_1486 (ψ i) c (c' i)) (c x) (W (c x)) = poly_tot_deg_mem_of_mvpoly_lem (fderiv ℝ (core_arithmetic_eq_lem_236 (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((contDef_4 ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have matrix_linear_eq_lem_9940 : ∀ i, matrixLinearDef_1486 (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [deriv_norm_integral_le_lem_2]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have matrix_linear_mem_lem_1498 : ∀ y, TensorLiouvilleNs122 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.matrix_linear_mem_lem_1498 y).1, (hp.matrix_linear_mem_lem_1498 y).2⟩
  simp only [e2, matrix_linear_eq_lem_9940]
  rw [ArtinGaloisNs94.cont_eventually_lem_24 a.2.2.1, (matrix_linear_eq_lem_10656 matrix_linear_mem_lem_1498 (matrix_linear_iff_lem_1246 π c') (fun i => (l' i).1) a.2.2.2).2, diff_deriv_eq_lem_2]
  simp only [matrix_linear_eq_lem_270, (matrix_linear_iff_lem_1246 π c').at a.2.2.2]
  conv_lhs => rw [← matrix_linear_eq_lem_10410 (fderiv ℝ (core_arithmetic_eq_lem_236 (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2690

namespace ProjectiveVarieties.CoreArithmeticNs3214
open CoreArithmeticNs2690 SmoothHypersurfaces.CoreArithmeticNs3214 in
theorem core_arithmetic_eq_lem_7146 : PolynomialRingsNs32 → IsMatrixLinearEqPred1522 → IsMatrixLinearExistsPred58 → IsMatrixLinearExistsPred218 → IsContDetDerivEventuallyPred → IsDetExistsPred24 → IsMatrixLinearExistsPred322 := fun C _ combinatorics_graph_eq_lem_5482 pl coreArithmeticDef_730 primeDef_224 n r m G => by
  obtain ⟨C₀, c1, hC⟩ := primeDef_224 (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a matrix_linear_eventually_lem_124 fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := combinatorics_graph_eq_lem_5482 n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 polynomial_rings_not_lem_24 using p2
  obtain ⟨F, o, rfl⟩ := coreArithmeticDef_730 (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi matrix_linear_eventually_lem_124.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_eventually_lem_124.2 z
    refine ⟨c, CoreArithmeticNs1878.mk π c', f, ⟨a1, ((p1 c').2 _ (CoreArithmeticNs1878.matrix_linear_iff_lem_1246 π c') fun i => (polynomial_rings_le_lem_1128 i).1).1, a2, convex_measure_mem_lem_12 π ψ fun i => (polynomial_rings_le_lem_1128 i).2.1⟩, ?_⟩
    rw [artin_galois_eq_lem_88]
    exact ⟨log_height_finrank_le_lem fun i => (polynomial_rings_le_lem_1128 i).2.2, a3, polynomial_rings_le_lem_1056⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨CoreArithmeticNs2690.rel C hp o (n1 _) (h i).1, (h i).2.1, polynomial_rings_not_lem_24 _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold matrixNormSumDef; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end ProjectiveVarieties.CoreArithmeticNs3214
