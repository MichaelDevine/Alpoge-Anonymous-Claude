import Proofs.PolynomialRings.ArtinGaloisNs2080MatrixLinearNs1698
import Proofs.ComplexAnalytic.ComplexAnalyticNs158PolynomialRingsNs2168
import Proofs.CoreArithmetic.AbCoreArithmeticEq
import Proofs.PolynomialRings.AbDetSumEq
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.P
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.H
open PureShimura.MatrixLinearNs806 (deriv_dvd_lem SL)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 (core_arithmetic_eq_lem_17920 matrixLinearDef_2 det_sum_mem_of_matrix_lem_6 complex_analytic_eq_lem_216 complex_analytic_eq_lem_522 complex_analytic_eq_lem_162 matrix_linear_eq_zero_lem_130)
variable {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) {x y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {k : ℕ}
  {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ}

theorem abs_eq_zero_lem_430 (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : idealSubmoduleDef c f y = idealSubmoduleDef c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [idealSubmoduleDef, idealSubmoduleDef, e y hy, this.fderiv_eq]
theorem det_card_eq_lem_6 (F : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : deriv_dvd_lem c F y = (of fun i => idealSubmoduleDef c (F i) y).det := rfl
theorem det_eq_lem_24 (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : deriv_dvd_lem c F y = deriv_dvd_lem c F' y :=
  congrArg det (congrArg of (funext fun i => abs_eq_zero_lem_430 c (e i) hy))
theorem mvpoly_poly_tot_deg_exists_lem_18 (h : D.MatrixLinearNs62 D α) : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bij_subset_lem h).1.1), L.submodule_abs_mem_lem_16 h.2.2⟩, h.2.2.2⟩
theorem matrix_mem_lem_68 (α : CoreArithmeticNs1920 D.n ℚ) : (submoduleMatrixMatrixDef_2 α).map ofReal = coeff_deg_sum_mem_lem α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem convexMeasureDef_598 (h : D.MatrixLinearNs62 D α) (hx : x ∈ D.X) : matrix_linear_eq_lem_120 D α x ∈ D.X := h.2.2.2 x hx
theorem submodule_eq_lem_418 (α β : CoreArithmeticNs1920 D.n ℚ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_eq_lem_120 D (α * β) x = matrix_linear_eq_lem_120 D α (matrix_linear_eq_lem_120 D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 D.n ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_170 (γ : matrixLinearDef_768 D.n) : cont_measurable_norm_eq_lem (submoduleDef_162 γ) k f = CombinatoricsGraphNs1064.idealIdealDef D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.detDef_26 b x ^ k) (congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem mvpoly_poly_eq_lem_2286 {M : ℕ} {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (w : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k) (i : κ) : D.ArtinGaloisNs1316 M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem polynomial_rings_eq_lem_1772 {M : ℕ} (h : D.ArtinGaloisNs1316 M k f) (n : ℕ) : D.ArtinGaloisNs1316 M (n * k) fun x => f x ^ n :=
  ⟨(CoreArithmeticNs3660 D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem matrix_eq_lem_724 {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem polynomial_rings_le_lem_1506 {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem polynomial_rings_ne_zero_lem_96 (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) {M : ℕ} (h : ∀ i, D.ArtinGaloisNs1316 M k (F i)) : D.ArtinGaloisNs1316 M ((c.N + 1) * k + 1) (deriv_dvd_lem c F) := wo D c M k F h

section
include cn
theorem IsAbsPropPred42 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : D.detDef_26 (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.detDef_26 (g' * g.map ofReal) y = D.detDef_26 g' (g *ᵥ y) * D.detDef_26 (g.map ofReal) y :=
  ((cn D).1 _ (matrix_det_eq_lem_186 a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem matrixLinearDef_888 (h : D.MatrixLinearNs62 D α) (hy : y ∈ D.X) : D.detDef_26 (coeff_deg_sum_mem_lem α) y ≠ 0 := matrix_mem_lem_68 α ▸ (IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 h) hy).1
theorem polynomial_rings_le_lem_56 (h : D.MatrixLinearNs62 D β) (hx : x ∈ D.X) : cont_measurable_norm_eq_lem (α * β) k f x = cont_measurable_norm_eq_lem β k (cont_measurable_norm_eq_lem α k f) x := by
  have := (IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 h) hx).2 (coeff_deg_sum_mem_lem α)
  rw [matrix_mem_lem_68] at this
  rw [cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, submodule_eq_lem_418, matrix_eq_lem_2252, this, mul_pow, div_div]; rfl
theorem core_arithmetic_mem_lem_912 {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : D.ArtinGaloisNs1316 M k f) (i : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hx : x ∈ D.X) : CombinatoricsGraphNs1064.idealIdealDef D γ k f x = f x := by
  rw [CombinatoricsGraphNs1064.idealIdealDef, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) hx).1)
end

include hc ce
theorem matrix_linear_eq_lem_128 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) {A : CoreArithmeticNs1920 c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.detDef_26 (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := matrix_det_eq_lem_186 a.1
  have ga := core_arithmetic_eq_lem_11372 a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have matrix_linear_eq_lem_9940 : ∀ η w, D.artinGaloisDef_152 D.y₀ *ᵥ η = I • η →
      matrixLinearDef_2 D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = matrixLinearDef_2 D η (c.B *ᵥ w) := fun η w e0 => by
    have f := ComplexAnalyticNs6.ComplexAnalyticNs104.matrixDef_10 c hc ce h e0
    have f' : D.artinGaloisDef_152 (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) ComplexAnalyticNs6.WittSubspaceNs1056.artinGaloisDef_232
      (ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 D.mem) (ComplexAnalyticNs6.WittSubspaceNs1056.shift (matrix_linear_eq_zero_lem_130 c v)) (matrix_linear_eq_zero_lem_130 c w)
    have z' : ∀ x, matrixLinearDef_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_analytic_eq_lem_522, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, matrixLinearDef_2 D (g' *ᵥ s) (g' *ᵥ t) = matrixLinearDef_2 D s t := fun s t => by
      rw [complex_analytic_eq_lem_162, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1780 f', ← complex_analytic_eq_lem_216, h1, h2, complex_analytic_eq_lem_216, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1780 f]
    simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := matrix_linear_exists_lem c hc ce mvpoly_poly_coeff_le_lem_62
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = matrix_linear_mem_lem_2370 D.L ℂ := mvpoly_poly_coeff_eq_lem_76 fun u x => by
    have b : ∀ s w, matrixLinearDef_2 D (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ s) (c.B *ᵥ w) = matrixLinearDef_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← complex_analytic_eq_lem_216, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_17600 (matrix_linear_eq_zero_lem_130 c w)]
    have a := matrix_linear_eq_lem_9940 _ (G *ᵥ x) (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_9828 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← complex_analytic_eq_lem_162, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = matrixLinearDef_2 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, complex_analytic_eq_lem_216, ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1780 (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_9828 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [PolynomialRingsNs280.detDef_26, ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_13114 c h]
  exact mul_right_cancel₀ (det_ne_zero_lem_14 D.mem) (this.trans (one_mul _).symm)

theorem det_exists_lem_42 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : ∃ T : CoreArithmeticNs1920 c.N ℂ, D.detDef_26 (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.ComplexAnalyticNs154 h → ∃ r, ∀ f, D.ComplexAnalyticNs154 f →
      idealSubmoduleDef c (fun x => h x * f (g *ᵥ x)) y = idealSubmoduleDef c f (g *ᵥ y) ᵥ* core_arithmetic_eq_lem_17920 (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := matrix_linear_exists_lem c hc ce (a.2 y hy)
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 y hy
  have deriv_coeff_nat_deg_le_lem_2 := deriv_sum_eq_of_coeff_lem c hc ce a m1 (G := G) (by rw [log_sum_prod_exists_lem]; exact g1)
  rw [log_sum_prod_exists_lem] at deriv_coeff_nat_deg_le_lem_2
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← matrix_eq_lem_1880 a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, core_arithmetic_eq_lem_6354 hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at deriv_coeff_nat_deg_le_lem_2 e
  have d := fun f (a : D.ComplexAnalyticNs154 f) y hy => (((polynomial_rings_iff_lem_422 c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, matrix_linear_eq_lem_128 c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_of_matrix_lem_42 (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [log_sum_prod_exists_lem]; exact d f o' _ (a.2 y hy)) deriv_coeff_nat_deg_le_lem_2)
  rw [idealSubmoduleDef, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v core_arithmetic_eq_lem_15176 => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, log_sum_prod_exists_lem, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem polynomial_rings_eq_lem_3836 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) (o : D.ComplexAnalyticNs154 f) (o' : ∀ i, D.ComplexAnalyticNs154 (F i)) :
    deriv_dvd_lem c (fun i x => f x * F i (g *ᵥ x)) y * D.detDef_26 (g.map ofReal) y = f y ^ (c.N + 1) * deriv_dvd_lem c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := det_exists_lem_42 c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [det_card_eq_lem_6, det_card_eq_lem_6, show (of fun i => idealSubmoduleDef c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => idealSubmoduleDef c (F i) (g *ᵥ y)) * core_arithmetic_eq_lem_17920 (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, det_sum_mem_of_matrix_lem_6, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => idealSubmoduleDef c (F i) (g *ᵥ y)).det * j

include cn
theorem matrix_det_card_eq_lem_2 (hy : y ∈ D.X) (o : D.ComplexAnalyticNs154 f) (o' : ∀ i, D.ComplexAnalyticNs154 (F i)) :
    deriv_dvd_lem c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * deriv_dvd_lem c F y := by
  have := polynomial_rings_eq_lem_3836 c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, core_arithmetic_eq_lem_21562 cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem polynomial_rings_eq_lem_6644 (h : D.MatrixLinearNs62 D α) (k : ℕ) : D.ComplexAnalyticNs154 fun x => 1 / D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k :=
  core_arithmetic_eq_lem_2016 (f := fun _ => 1) ((CoreArithmeticNs3660 D).one_mem).1 (det_norm_ne_zero_lem cn _).1 (fun _ => matrixLinearDef_888 cn h) k
theorem polynomial_rings_eq_lem_1120 (h : D.MatrixLinearNs62 D α) (hy : y ∈ D.X) (o : ∀ i, D.ComplexAnalyticNs154 (F i)) :
    deriv_dvd_lem c (fun i => cont_measurable_norm_eq_lem α k (F i)) y = cont_measurable_norm_eq_lem α ((c.N + 1) * k + 1) (deriv_dvd_lem c F) y := by
  have := polynomial_rings_eq_lem_3836 c hc ce (mvpoly_poly_tot_deg_exists_lem_18 h) hy (polynomial_rings_eq_lem_6644 cn h k) o
  have j := matrixLinearDef_888 cn h hy
  rw [matrix_mem_lem_68] at this
  rw [det_eq_lem_24 c (F := fun i => cont_measurable_norm_eq_lem α k (F i)) (F' := fun i x => 1 / D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k * F i (submoduleMatrixMatrixDef_2 α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, cont_measurable_norm_eq_lem, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem polynomial_rings_exists_lem_414 (lv : PureShimura.F.CanonicalHeights) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (sl : SL) {C : D.LinearRecurrenceNs6} (w : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 (C.θ 3) k) (h : D.MatrixLinearNs62 D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.ArtinGaloisNs1316 M k (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i))) ∧ ∀ a, D.ArtinGaloisNs1316 M (k * ((c.N + 1) * k + 1)) (matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.ArtinGaloisNs1316 (3 * M) k (mvpolyPolyDef_720 C i) := fun i => polynomial_rings_eq_lem_7414 lv (dvd_mul_right _ _) (mvpoly_poly_eq_lem_2286 w i)
  have a2 : ∀ i, D.ArtinGaloisNs1316 (3 * M) k (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C i)) := fun i => polynomial_rings_eq_lem_7414 lv (dvd_mul_left _ _) (s k (mvpolyPolyDef_720 C i) (mvpoly_poly_eq_lem_2286 w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.ArtinGaloisNs1316 (3 * M) k ((mvpolyPolyDef_720 C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := witt_subspace_eq_lem_688 (polynomial_rings_ne_zero_lem_96 c wo (matrix_eq_lem_724 _ a3 (a2 a.2.2) a.2.1)) (polynomial_rings_eq_lem_1772 (polynomial_rings_ne_zero_lem_96 c wo a3) (k - 1))
  rw [polynomial_rings_le_lem_1506 w.1]
  unfold matrix_det_ne_zero_of_lin_indep_lem_4
  exact this

omit c in
theorem mvpoly_poly_le_lem_86 (lv : PureShimura.F.CanonicalHeights) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (sl : SL) : ConvexMeasureNs2218 := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := polynomial_rings_exists_lem_414 c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (det_eq_lem_24 c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, polynomial_rings_le_lem_56 cn h hy, matrix_eq_lem_170, cont_measurable_norm_eq_lem, cont_measurable_norm_eq_lem, 
        core_arithmetic_mem_lem_912 cn (f := mvpolyPolyDef_720 C a.2.2) (mvpoly_poly_eq_lem_2286 w _) i (convexMeasureDef_598 h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i)
  have t : ∀ i, ∀ y ∈ D.X, mvpolyPolyDef_720 C i y = cont_measurable_norm_eq_lem (submoduleDef_162 γ) k (mvpolyPolyDef_720 C i) y := fun j y hy => by
    rw [matrix_eq_lem_170]; exact (core_arithmetic_mem_lem_912 cn (mvpoly_poly_eq_lem_2286 w j) i hy).symm
  have e1 := polynomial_rings_eq_lem_1120 c hc ce cn (k := k) (F := mvpolyPolyDef_720 C ∘ a.1) g hx fun _ => (mvpoly_poly_eq_lem_2286 w _).1.1
  have e2 := polynomial_rings_eq_lem_1120 c hc ce cn (k := k) (F := Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1 (cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.ComplexAnalyticNs154 f).2 ⟨(a1 _).1.1, fun _ _ => (mvpoly_poly_eq_lem_2286 w _).1.1⟩)
  rw [matrix_det_ne_zero_of_lin_indep_lem_4, (det_eq_lem_24 c (F := mvpolyPolyDef_720 C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (det_eq_lem_24 c (F := Function.update (mvpolyPolyDef_720 C ∘ a.1) a.2.1
    (cont_measurable_norm_eq_lem (α * submoduleDef_162 γ) k (mvpolyPolyDef_720 C a.2.2))) (fun j y hy => ?_) hx).trans e2, matrix_eq_lem_170, matrix_eq_lem_170, CombinatoricsGraphNs1064.idealIdealDef, CombinatoricsGraphNs1064.idealIdealDef,
    CombinatoricsGraphNs1064.idealIdealDef, matrix_det_ne_zero_of_lin_indep_lem_4, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, polynomial_rings_le_lem_56 cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end PureShimura.ArtinGaloisNs2080.P
