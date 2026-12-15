import Proofs.CoreArithmetic.QCoreArithmeticMemPart2
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}

theorem core_arithmetic_exists_of_val_lem_2 {I τ} (c : IsMvpolyPolyPropPred34 m V x I τ) {t : ℂˣ} (u : V.valuation t.1 = 1) :
    ∃ τ', IsMvpolyPolyPropPred34 m V (t • x) I τ' := by
  obtain ⟨θ, h⟩ := submodule_eq_lem_242 (artin_galois_le_lem_2234 (a := fun b => (t.1⁻¹ • MvPowerSeries.X b : PolynomialRingsNs8 T ℂ)) (fun b => by simp) τ) (MvPowerSeries.C t.1)
  obtain ⟨d, k, n⟩ := c.2.1
  have e : ∀ f, MvPowerSeries.constantCoeff (θ f) = T.ev (t • x) f := fun f => by
    rw [poly_coeff_nat_deg_mem_lem_2 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h j _ (coeff_eq_lem_306 f j), map_mul, map_pow, core_arithmetic_eq_lem_1934, c.2.2.1, MvPowerSeries.constantCoeff_C, mul_comm]; exact (coeff_eq_lem_306 f j t x).symm
  refine ⟨θ, core_arithmetic_eq_of_val_lem_8 c.1 u, ⟨d, k, ?_⟩, e, fun b => by
    rw [h 1 _ (m.matrix_linear_mem_lem_1776 _), core_arithmetic_eq_lem_9244 _ _ (c.2.2.2 b), show T.ev (t • x) _ = _ from m.matrix_linear_mem_lem_1776 _ t x, pow_one, pow_one, add_mul, ← map_mul, mul_comm,
      mul_comm _ (MvPowerSeries.C _), ← MvPowerSeries.smul_eq_C_mul, smul_inv_smul₀ t.ne_zero]⟩
  rw [show T.ev (t • x) _ = _ from SchemesCurvesNs.P.deg_eq_lem_74 d I t x, map_mul, map_pow, u, one_pow, one_mul, n]
theorem core_arithmetic_eq_lem_13912 (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) : IsMatrixLinearEqPred868 := by
  intro _ matrixDetMatrixDef_20 mvpoly_poly_ideal_mem_lem_2 _ _ inj matrix_linear_mem_lem_1216 tor matrix_linear_eq_lem_12650 abs_lt_lem_418 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 matrix_linear_iff_lem_120 t1 rec h_step_hyp_44524 schemes_curves_eq_lem_1218 h_step_hyp_48926 h_step_hyp_9070 S al D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134 m₀ m0'
  obtain ⟨T, o, m, is⟩ := tower matrixDetMatrixDef_20 (S.C D)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_lt_lem_418 D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨x, rfl, r⟩ := mvpoly_poly_eq_lem_1986 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨E, P, coreArithmeticDef_584⟩ := matrix_linear_iff_of_submodule_lem_24 tensor_liouville_eq_lem e2 MatrixLinearSizeNs D
  obtain ⟨f1, f2⟩ := val_lt_lem_18 matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 is r (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  have R := rec D (S.C D) _ 𝔱 ⟨S⟩ matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨(h_step_hyp_48926 S al D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1, core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (schemes_curves_eq_lem_1218 S al D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134 m₀ m0') (h_step_hyp_44524 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 three_pos dvd_rfl is))
    (prime_eq_lem_160 (prime_coprime_val_eq_lem three_pos))) fun l _ lp ⟨⟨d1, d2⟩, core_arithmetic_le_lem_1308⟩ => core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 d1 (tor D _ 𝔱 (3 * m₀) matrix_linear_mem_of_mvpoly_poly_lem_134
      (by positivity))) (core_arithmetic_eq_lem_14050 (h_step_hyp_48926 S al D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).2 (h_step_hyp_9070 S al D _ 𝔱 3 T o m matrix_linear_mem_of_mvpoly_poly_lem_134 three_pos dvd_rfl is rfl)))
      (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 R.1.2 R.2) (core_arithmetic_eq_lem_14050 f2 (matrix_linear_eq_lem_12650 D _ 3 T o m three_pos dvd_rfl is _ 𝔱 l matrix_linear_mem_of_mvpoly_poly_lem_134 R lp (lp.coprime_iff_not_dvd.1 core_arithmetic_le_lem_1308.symm) d2))))
      (prime_eq_lem_160 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 polynomial_rings_eq_lem_4406 coreArithmeticDef_584) (prime_coprime_val_eq_lem three_pos)) (matrix_linear_eq_lem_9710 f1 (prime_eq_lem_202 ((mvpoly_poly_ideal_mem_lem_2 T m m).2 x r)))))) ?_⟩
  rintro p v hp ⟨⟨⟨⟨deriv_norm_integral_le_lem_2, tr⟩, absDef_436, fr⟩, ⟨rc, mvpolyPolyDef_182⟩, f2, complexAnalyticDef_134⟩, ⟨⟨⟨G, polynomial_rings_eq_lem_4404, -, polynomial_rings_eq_lem_3516, -⟩, i⟩, core_arithmetic_ne_zero_lem_70⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : SchemesCurvesNs588 v (o.pr x) 𝔱 (o.mat δ) := matrix_linear_eq_lem_10276 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have matrix_linear_mem_lem_1776 := (val_eq_lem_326 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at matrix_linear_mem_lem_1776
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.matrix_linear_mem_lem_1776 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := core_arithmetic_exists_of_val_lem_2 c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [matrix_linear_mem_lem_1776])
  obtain ⟨s, Φ, B, h⟩ := complexAnalyticDef_134 δ _ I τ ty' (polynomial_rings_exists_lem_664 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 T m v.V p G _ I τ c
  obtain ⟨j, f, coreArithmeticDef_1330, fd, linear_recurrence_eq_lem_96, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (polynomial_rings_eq_lem_3516 rfl).2 j f coreArithmeticDef_1330 fd
  have artin_galois_mem_lem_526 : ∀ {σ}, v.ArtinGaloisNs1728 σ → IsCoeffExistsPred14 v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (artin_galois_mem_lem_526 F)).imp_right And.left,
    deriv_norm_integral_le_lem_2.1, absDef_436, ⟨fun σ y' u F n M j a => ?_, k, H, H1, polynomial_rings_exists_lem_664 _ x ▸ (H2 _ c.1).2 linear_recurrence_eq_lem_96, fun y un => ?_⟩, fun σ u π F => mvpolyPolyDef_182 σ u π (artin_galois_mem_lem_526 F)⟩,
    deriv_norm_integral_le_lem_2.2, (polynomial_rings_eq_lem_3516 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := core_arithmetic_exists_lem_518 n₀ n
    have M0 := Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp a)
    obtain ⟨g, g1, g2⟩ := artin_galois_exists_lem_82 is b
    refine ⟨β, b, ?_, (artin_galois_iff_of_prime_lem P i hp M0 (core_arithmetic_ne_zero_lem_468 n)).1 (matrix_linear_eq_lem_13402 P i (matrix_linear_mem_lem_992 P i β.1 ((rc _ j (core_arithmetic_ne_zero_lem_70.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (matrix_eq_lem_1324 β.1 _ ▸ matrix_linear_eq_lem_7030 P i (matrix_eq_lem_450 (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← polynomial_rings_exists_lem_664 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← polynomial_rings_exists_lem_664 s, B.pb.2, ← artin_galois_eq_lem_326 g2]
    exact artin_galois_ne_zero_lem_312 ((polynomial_rings_eq_lem_4404 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (polynomial_rings_eq_lem_4404 z).1 ⟨_, un.choose_spec.1⟩
    rw [← polynomial_rings_exists_lem_664 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (polynomial_rings_exists_lem_664 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.artin_galois_mem_lem_1256 coreArithmeticDef_1330 g b, T.matrix_linear_eq_lem_3452]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (artin_galois_iff_lem_124 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩

end PureShimura.MatrixLinearNs832.Q
