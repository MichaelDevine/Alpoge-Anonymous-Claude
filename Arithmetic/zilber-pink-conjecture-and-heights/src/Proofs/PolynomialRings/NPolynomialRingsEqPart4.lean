import Proofs.PolynomialRings.NPolynomialRings1302
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.NIdealEq218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.N
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MvPolynomial (eval₂Hom)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' L'' d : ℕ} {a : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {c : CoreArithmeticNs3552 e L''}
  {α β : CoreArithmeticNs1920 D.n ℚ} {T : mvpolyPolySuppDef_14 e} (κ : X.WittSubspaceNs754 e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem polynomial_rings_eq_lem_5522 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (e1 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) : IsCoprimeExistsPred26 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( (ideal_eq_lem_218 coeff_nat_deg_sum_iff_lem).mono fun {D _ p _} e κ M matrixDef_390 a ha M' cM' b hb => by
  have w := core_arithmetic_eq_lem_20546 coeff_nat_deg_sum_iff_lem e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨polynomial_rings_eq_lem_762 κ ha hb o, (polynomial_rings_prop_lem_392 (X.matrix_linear_eq_lem_2590 o) x).1, IsCoreArithmeticEqPred1214 (X.matrix_linear_eq_lem_9084 o) x,
    (CoreArithmeticNs3984.witt_subspace_exists_lem_64 e ha).elim fun _ l => schemes_curves_prop_lem_438 (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.matrix_linear_eq_lem_13480 ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb tac_step u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (matrixDef_390.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := polynomial_rings_iff_lem_290 κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, convex_measure_eq_lem_4552, q⟩ := IsIdealAbsExistsPred (W := e.W) complexAnalyticDef_134 w.1 ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ b.measurableDef_2
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := complexAnalyticDef_134 p _ _ U.S η w.1 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (polynomial_rings_eq_lem_762 κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := complexAnalyticDef_134 p _ _ B₁ π₀ w.1 V.pad ((matrix_linear_eq_lem_9940 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (convex_measure_eq_lem_4552 i)).symm.trans (tac_step.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, matrixLinearDef_510, rfl⟩ := val_mem_lem (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.combinatoricsGraphDef_306 w₃).symm.trans s, o, o', hm, matrixLinearDef_510, ?_, ?_, polynomial_rings_eq_lem_4690 κ m m X.matrix_linear_eq_zero_lem_552 matrix_linear_eq_lem_9940 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert polynomial_rings_eq_lem_4690 κ m hb o' matrix_linear_eq_lem_9940 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (tac_step.1 i))).symm)
end PureShimura.ArtinGaloisNs1838.N
