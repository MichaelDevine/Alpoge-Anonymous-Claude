import Proofs.CoreArithmetic.GMvpolyPolyDet
import Proofs.PolynomialRings.PComplexAnalytic134
import Proofs.CoreArithmetic.CoreArithmeticNs170MatrixEq1324
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.G
open Matrix Complex Filter Topology PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P
open scoped Classical
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
variable {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {M N : ℕ}

structure PolynomialRingsNs2228 : Prop where
  (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540)
  (deriv_eq_of_has_deriv_lem : ∀ (D : PolynomialRingsNs280), ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : MatrixLinearNs806.IsMatrixLinearLtPred46)
  (sl : IsTensorLiouvilleIffPred8) (du : F.IsLinIndepCardExistsPred) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430)
def MatrixLinearNs2386 (D D' : PolynomialRingsNs280) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem MatrixLinearNs2386.symm (h : MatrixLinearNs2386 D D' α β) : MatrixLinearNs2386 D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem MatrixLinearNs2386.prime_spectrum_ideal_norm_ideal_le_lem_2 (h : MatrixLinearNs2386 D D' α β) : D.MatrixLinearNs62 D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem MatrixLinearNs2386.core_arithmetic_eq_lem_134 (h : MatrixLinearNs2386 D D' α β) : ∃ d, ArtinGaloisNs3002 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_184 α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem MatrixLinearNs2386.matrixLinearDef_962 (h : MatrixLinearNs2386 D D' α β) (y) : mvpoly_poly_eq_lem_4 β (mvpoly_poly_eq_lem_4 α y) = y := by rw [← core_arithmetic_eq_lem_9512, h.2.2.1, matrix_linear_ne_zero_lem_240]
theorem sum_mem_lem_286 {E : PolynomialRingsNs280} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨MatrixLinearNs806.CoreArithmeticNs170.combinatorics_graph_le_lem_412 h.1 h'.1, fun y m => (core_arithmetic_eq_lem_9512 (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem core_arithmetic_eq_lem_13768 (Y : PolynomialRingsNs2228) (h : D.MatrixLinearNs62 D' α) (c : D.CombinatoricsGraphNs366 y) : D'.CombinatoricsGraphNs366 (mvpoly_poly_eq_lem_4 α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.complex_analytic_eq_lem_634 D D' α _ y h (L.abelian_heights_eq_lem_404 (Y.core_arithmetic_le_lem_6338 D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.1)
  exact ((Y.abs_subset_lem D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.finrankDef_12 · _) b).trans (a.trans (((Y.abs_subset_lem D).2.1 y c.1).1 c)))
variable (D) in
def SchemesCurvesNs400 : Subgroup (CoreArithmeticNs1920 D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨sum_mem_lem_286 b.1 a.1, sum_mem_lem_286 a.2 b.2⟩⟩, coeff_eq_zero_lem_218, coeff_eq_zero_lem_218⟩,
  And.symm⟩
theorem core_arithmetic_eq_lem_4480 (g : SchemesCurvesNs400 D) : MatrixLinearNs2386 D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (SchemesCurvesNs400 D) D.X where
  smul g y := ⟨mvpoly_poly_eq_lem_4 g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext matrix_linear_ne_zero_lem_240
  mul_smul _ _ _ := Subtype.ext (core_arithmetic_eq_lem_9512 _)
theorem matrix_eq_lem_1324 {n : ℕ} (γ δ : matrixLinearDef_768 n) : matrixMatrixDef_106 (γ * δ).1 = matrixMatrixDef_106 γ.1 * matrixMatrixDef_106 δ.1 := L.matrix_eq_lem_940 γ δ
theorem core_arithmetic_mem_lem_410 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : D.MatrixLinearNs62 D (matrixMatrixDef_106 γ.1) := (L.card_abs_eq_lem_4 D M).2 γ (((L.card_abs_eq_lem_4 D M).1 γ).1 h).1
theorem val_lt_lem_128 (h : α * β = 1) (γ δ : matrixLinearDef_768 D'.n) : β * (matrixMatrixDef_106 γ.1 * α) * (β * (matrixMatrixDef_106 δ.1 * α)) = β * (matrixMatrixDef_106 (γ * δ).1 * α) := by
  rw [matrix_eq_lem_1324, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem norm_eq_lem_24 (h : β * α = 1) : β * (matrixMatrixDef_106 (1 : matrixLinearDef_768 D'.n).1 * α) = 1 := by rw [show matrixMatrixDef_106 (1 : matrixLinearDef_768 D'.n).1 = 1 from L.matrix_eq_lem_1670, Matrix.one_mul, h]
def MatrixLinearNs2386.lam (h : MatrixLinearNs2386 D D' α β) : D'.core_arithmetic_eq_of_matrix_lem_476 1 →* SchemesCurvesNs400 D := .mk' (fun γ => ⟨⟨β * (matrixMatrixDef_106 γ.1.1 * α), β * (matrixMatrixDef_106 γ.1⁻¹.1 * α), by
  rw [val_lt_lem_128 h.2.2.2, mul_inv_cancel, norm_eq_lem_24 h.2.2.1], by rw [val_lt_lem_128 h.2.2.2, inv_mul_cancel, norm_eq_lem_24 h.2.2.1]⟩, sum_mem_lem_286 (sum_mem_lem_286 h.1 (core_arithmetic_mem_lem_410 γ.2).2.2)
    h.2.1, sum_mem_lem_286 (sum_mem_lem_286 h.1 (core_arithmetic_mem_lem_410 γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (val_lt_lem_128 h.2.2.2 _ _).symm)
theorem MatrixLinearNs2386.matrix_iff_lem_50 (h : MatrixLinearNs2386 D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = matrixMatrixDef_106 γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem MatrixLinearNs2386.core_arithmetic_eq_lem_1884 (h : MatrixLinearNs2386 D D' α β) (γ) (y : D.X) : mvpoly_poly_eq_lem_4 α (h.lam γ • y).1 = arithmeticAction γ.1 (mvpoly_poly_eq_lem_4 α y.1) :=
  (core_arithmetic_eq_lem_9512 α).symm.trans ((congrArg (mvpoly_poly_eq_lem_4 · y.1) (h.matrix_iff_lem_50.1 rfl)).trans ((core_arithmetic_eq_lem_9512 _).trans (congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ.1) _)))
def MatrixLinearNs2386.ConvexMeasureSitesNs (h : MatrixLinearNs2386 D D' α β) (N : ℕ) : Subgroup (SchemesCurvesNs400 D) := ((D'.core_arithmetic_eq_of_matrix_lem_476 N).subgroupOf (D'.core_arithmetic_eq_of_matrix_lem_476 1)).map h.lam
theorem MatrixLinearNs2386.convex_measure_mem_lem_12 (h : MatrixLinearNs2386 D D' α β) {g} : g ∈ h.ConvexMeasureSitesNs N ↔ ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * g.1.1 = matrixMatrixDef_106 γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.matrix_iff_lem_50.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd N) a⟩, a, h.matrix_iff_lem_50.2 b⟩⟩
theorem MatrixLinearNs2386.le (h : MatrixLinearNs2386 D D' α β) (d : M ∣ N) : h.ConvexMeasureSitesNs N ≤ h.ConvexMeasureSitesNs M := Subgroup.map_mono (Subgroup.comap_mono (MatrixLinearNs806.core_arithmetic_le_lem_6248 d))
theorem core_arithmetic_exists_lem_64 : MatrixLinearNs2386 D D 1 1 := core_arithmetic_eq_lem_4480 1
theorem MatrixLinearNs2386.mvpoly_poly_exists_lem_2 {E : PolynomialRingsNs280} {α' β'} (h : MatrixLinearNs2386 D D' α β) (h' : MatrixLinearNs2386 D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.ConvexMeasureSitesNs N ≤ h'.ConvexMeasureSitesNs M := by
  obtain ⟨N, q, -, k⟩ := (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_mem_lem_14 D' E (α' * β) (MatrixLinearNs2386.prime_spectrum_ideal_norm_ideal_le_lem_2 (β := α * β') ⟨sum_mem_lem_286 h.2.1 h'.1, sum_mem_lem_286 h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.convex_measure_mem_lem_12.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def coreArithmeticDef_1672 (f : D.X → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem core_arithmetic_eq_lem_20770 (f : D.X → ℂ) (h : y ∈ D.X) : coreArithmeticDef_1672 f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def submoduleMatrixDef : Subalgebra ℂ (D.X → ℂ) := (CoreArithmeticNs3660 D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : f ∈ D.IsNormAbsExistsPred8) : submoduleMatrixDef D := ⟨fun y => f y, f, h, rfl⟩
theorem matrix_linear_mem_lem_1170 (F : submoduleMatrixDef D) : coreArithmeticDef_1672 F.1 ∈ D.IsNormAbsExistsPred8 := F.2.elim fun _ h => core_arithmetic_mem_lem_1202 h.1 fun _ m => (core_arithmetic_eq_lem_20770 _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : submoduleMatrixDef D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (submoduleMatrixDef D).val
variable (c : ComplexAnalyticNs30 D) (Y : PolynomialRingsNs2228)
theorem diff_deriv_mem_lem (F : submoduleMatrixDef D) (y : D.X) : DifferentiableAt ℂ (fun v => coreArithmeticDef_1672 F.1 (c.pt v)) (c.cd y) :=
  ((polynomial_rings_iff_lem_422 c).1 (matrix_linear_mem_lem_1170 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem deriv_eq_lem_584 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem matrix_linear_exists_of_poly_lem {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 : IsDomain (submoduleMatrixDef D) :=
  have : Nontrivial (submoduleMatrixDef D) := (ev ⟨_, mvpoly_poly_coeff_le_lem_62⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (submoduleMatrixDef D) := ⟨fun {F G} e => (ArtinGaloisNs2080.P.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 Y.core_arithmetic_le_lem_6338 _ (matrix_linear_mem_lem_1170 F) _ (matrix_linear_mem_lem_1170 G) fun x m => by
    rw [core_arithmetic_eq_lem_20770 _ m, core_arithmetic_eq_lem_20770 _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (core_arithmetic_eq_lem_20770 _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (core_arithmetic_eq_lem_20770 _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem norm_integral_eq_of_measurable_lem (sum_le_lem_556 : IsAnalyticNormEventuallyPred) : IsIntegrallyClosed (submoduleMatrixDef D) := by
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (submoduleMatrixDef D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := submoduleMatrixDef D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have matrix_linear_eq_lem_6810 := fun F : submoduleMatrixDef D => ((Y.finrankDef_12 D c).choose_spec.2.2.2 _).1 (matrix_linear_mem_lem_1170 F).1
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ K : IsPolynomialRingsEqPred490 D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖coreArithmeticDef_1672 a.1 y‖ ≤ K y * ‖coreArithmeticDef_1672 b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (matrix_linear_mem_lem_1170 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖coreArithmeticDef_1672 (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (matrix_linear_eq_lem_6810 _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := matrix_linear_exists_of_poly_lem (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [core_arithmetic_eq_lem_20770 _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (matrix_linear_le_lem_14 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (matrix_linear_le_lem_14 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← core_arithmetic_eq_lem_20770 b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := sum_le_lem_556 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (matrix_linear_eq_lem_6810 a) (matrix_linear_eq_lem_6810 b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((linear_recurrence_eq_lem_486 v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (linear_recurrence_eq_lem_500 _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (linear_recurrence_eq_lem_486 v u)
    (((not_eventually.1 fun z' => hz ((matrix_linear_eq_lem_6810 b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact linear_recurrence_eq_lem_500 _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(polynomial_rings_iff_lem_422 c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), linear_recurrence_eq_lem_320.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, core_arithmetic_eq_lem_20770 _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem deriv_mem_lem_6 (F : submoduleMatrixDef D) (w) : (fun y => fderiv ℂ (fun v => coreArithmeticDef_1672 F.1 (c.pt v)) (c.cd y) w) ∈ D.IsNormAbsExistsPred8 :=
  let ⟨_, h1, h2, _⟩ := Y.finrankDef_12 D c
  (h1 _).1 (h2 (fun v => coreArithmeticDef_1672 F.1 (c.pt v)) ((h1 _).2 (core_arithmetic_mem_lem_1202 (matrix_linear_mem_lem_1170 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def val_iff_lem_160 (p : Fin c.N) : Derivation ℂ (submoduleMatrixDef D) (submoduleMatrixDef D) := .mk' ⟨⟨fun F => mk (deriv_mem_lem_6 c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((deriv_eq_lem_584 c (g := fun x => coreArithmeticDef_1672 F.1 x + coreArithmeticDef_1672 G.1 x) (fun x m => by simp only [core_arithmetic_eq_lem_20770 _ m]; rfl)
    y).trans (fderiv_fun_add (diff_deriv_mem_lem c F y) (diff_deriv_mem_lem c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((deriv_eq_lem_584 c (g := fun x => a * coreArithmeticDef_1672 F.1 x) (fun x m => by simp only [core_arithmetic_eq_lem_20770 _ m]; rfl) y).trans (fderiv_const_mul (diff_deriv_mem_lem c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((deriv_eq_lem_584 c (g := fun x => coreArithmeticDef_1672 F.1 x * coreArithmeticDef_1672 G.1 x) (fun x m => by
    simp only [core_arithmetic_eq_lem_20770 _ m]; rfl) y).trans (fderiv_fun_mul (diff_deriv_mem_lem c F y) (diff_deriv_mem_lem c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, core_arithmetic_eq_lem_20770 _ y.2, core_arithmetic_eq_lem_20770 _ y.2]; rfl))
def polynomialRingsDef_2 (g : SchemesCurvesNs400 D) : submoduleMatrixDef D →ₐ[ℂ] submoduleMatrixDef D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, core_arithmetic_mem_lem_1058 c c Y.hc Y.ce g.2.1 (matrix_linear_mem_lem_1170 F), funext fun y => core_arithmetic_eq_lem_20770 _ (g • y).2⟩
def matrix_linear_ne_zero_lem_760 (g : SchemesCurvesNs400 D) : Matrix (Fin c.N) (Fin c.N) (submoduleMatrixDef D) := of fun p q => mk (core_arithmetic_mem_lem_908 c c Y.hc Y.ce Y.finrankDef_12 g⁻¹.2.1 q p)
theorem det_eq_lem_164 (g : SchemesCurvesNs400 D) (y : D.X) : ev (g • y) (matrix_linear_ne_zero_lem_760 c Y g).det = D.detDef_26 (coeff_deg_sum_mem_lem g.1.1) y := by
  have := core_arithmetic_eq_of_matrix_lem_250 c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(core_arithmetic_eq_lem_4480 g).2.2.1, matrix_mem_lem_152 c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (core_arithmetic_eq_lem_16840 c Y.hc Y.ce (core_arithmetic_eq_lem_4480 g).prime_spectrum_ideal_norm_ideal_le_lem_2 y.2), matrix_linear_lt_lem_268, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def matrix_linear_eq_lem_14106 (sum_le_lem_556 : IsAnalyticNormEventuallyPred) : ComplexAnalyticNs58 where
  Y := D.X
  H := submoduleMatrixDef D
  dom := matrix_linear_prop_of_mvpoly_poly_lem_2 Y
  norm_integral_eq_of_measurable_lem := norm_integral_eq_of_measurable_lem c Y sum_le_lem_556
  ev := ev
  cm := {y | D.CombinatoricsGraphNs366 y.1}
  den F h := Subtype.ext (funext fun y => (core_arithmetic_eq_lem_20770 _ y.2).symm.trans (ArtinGaloisNs2080.P.den c Y.core_arithmetic_le_lem_6338 Y.abs_subset_lem (matrix_linear_mem_lem_1170 F) (one_mem _) mvpoly_poly_coeff_le_lem_62 one_ne_zero
    (fun p q _ => (core_arithmetic_eq_lem_20770 _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := val_iff_lem_160 c Y
  G := SchemesCurvesNs400 D
  π := .mk' (fun g => .ofAlgHom (polynomialRingsDef_2 c Y g⁻¹) (polynomialRingsDef_2 c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  prop_fld_368 g F y := congrArg F.1 (inv_smul_smul g y)
  prop_fld_1168 g _ := core_arithmetic_eq_lem_13768 Y (core_arithmetic_eq_lem_4480 g).prime_spectrum_ideal_norm_ideal_le_lem_2
  j g := (matrix_linear_ne_zero_lem_760 c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((deriv_eq_lem_584 c (g := fun x => coreArithmeticDef_1672 F.1 (mvpoly_poly_eq_lem_4 g⁻¹.1.1 x)) (fun x m => (core_arithmetic_eq_lem_20770 _ m).trans
      (core_arithmetic_eq_lem_20770 _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (log_card_sum_le_lem c c Y.hc Y.ce g⁻¹.2.1 y.2 (diff_deriv_mem_lem c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ core_arithmetic_exists_lem_64.ConvexMeasureSitesNs M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((core_arithmetic_exists_lem_64.le
    (dvd_mul_right M N)).trans l) ((core_arithmetic_exists_lem_64.le (dvd_mul_left N M)).trans k)⟩, fun g => (core_arithmetic_exists_lem_64.mvpoly_poly_exists_lem_2 (core_arithmetic_eq_lem_4480 g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (core_arithmetic_exists_lem_64.convex_measure_mem_lem_12.2 (((core_arithmetic_eq_lem_4480 g).symm.convex_measure_mem_lem_12.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (core_arithmetic_eq_lem_4480 g).2.2.1)))⟩)))⟩⟩

end PureShimura.MatrixLinearNs14.G
