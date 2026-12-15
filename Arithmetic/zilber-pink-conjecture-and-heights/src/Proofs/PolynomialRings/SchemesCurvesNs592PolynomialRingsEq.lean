import Proofs.PolynomialRings.SchemesCurvesNs592MatrixLinearLe
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.SchemesCurvesNs592CoreArithmeticLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
open MatrixLinearNs1452 (G PolynomialRingsNs1658 MatrixLinearNs2206)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : CoreArithmeticNs1920 n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : CoreArithmeticNs812 n m R} {U J : SchemesCurvesNs794 p W m}
theorem polynomial_rings_eq_lem_6814 (h : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (h' : MatrixLinearNs1452.IsIdealIffPred4) (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (cl : IsCoreArithmeticIffPred54) (e1 : IsAbsSumLePred38) (matrix_linear_eq_lem_9940 : IsMvpolyPolyDetExistsPred6) (fb : IsIdealExistsPred2) : IsCoreArithmeticExistsPred198 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, mvpoly_poly_le_of_submodule_lem⟩ := core_arithmetic_lt_lem_262 h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U core_arithmetic_eq_lem_20546 h_le_hyp_12734 I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, ideal_det_eq_lem_4⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, matrix_prime_eq_lem_4 σ⟩, ideal_det_eq_lem_4⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U core_arithmetic_eq_lem_20546 h_le_hyp_12734).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], MatrixLinearNs1720 p T → MatrixLinearNs2206 H T := fun P => (κ.submoduleZmodDef_2 _ (core_arithmetic_eq_of_prime_lem_112 hp hc (matrix_linear_eq_lem_128 P))).1
  obtain ⟨u, artinGaloisDef_260, -, h_le_hyp_10430⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := PrimeStruct90 ex el hp hc κ mvpoly_poly_le_of_submodule_lem U.pad I.ok.1.pad.2 artinGaloisDef_260 (hu u h_le_hyp_10430) k
  let V : SchemesCurvesNs794 p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ schemes_curves_eq_lem_3998 U.measurableDef_2 b.measurableDef_2⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V core_arithmetic_eq_lem_20546
  obtain ⟨η, h_norm_le_hyp_86, hη⟩ := finrank_submodule_matrix_exists_lem hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, mvpoly_poly_ideal_mem_lem_34, polynomialRingsDef_692, ub⟩ := loc η
  have hm' : MatrixLinearNs2814 U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have val_fld_2010 : I'.c.φ.comp π = π.comp ψ := schemes_curves_eq_of_prime_lem_4 el hp b.pad b.measurableDef_2 J.pad b.mvpoly_poly_le_of_submodule_lem I'.ok.1.pad.2 b.polynomialRingsDef_124 φ'
  have polynomial_rings_eq_lem_4404 : IsSchemesCurvesMemPred4 H (g.map π) := ⟨matrix_exists_lem_160 b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := matrix_linear_eq_of_matrix_lem_218 val_fld_2010 b.eq
  obtain ⟨I₁, x₁, e₁⟩ := matrixDef_10 matrix_linear_eq_lem_9940 core_arithmetic_eq_lem_20546 (γ J.pad) w I' (polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 artinGaloisDef_260 i) π) (by rw [G', h_le_hyp_10430, Matrix.map_mul, linear_recurrence_eq_lem_474]; rfl)
    (polynomial_rings_prop_lem_392 b.aut π) polynomial_rings_eq_lem_4404 sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (schemes_curves_finite_lem_6 π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f h_step_hyp_37228 val_fld_632 ⟨v, IsIntegralExistsPred, matrix_linear_eventually_lem_124, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := mvpoly_poly_ideal_mem_lem_34 y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π h_norm_le_hyp_86).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := polynomialRingsDef_692 (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U core_arithmetic_eq_lem_20546).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := artin_galois_eq_of_prime_lem_122 Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.artin_galois_eq_of_matrix_lem F f z
    have := core_arithmetic_eq_zero_lem_70 z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (core_arithmetic_iff_lem_800.2 h_step_hyp_37228.1) φ)
    have ideal_norm_ideal_iff_lem := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 val_fld_632 φ) d)
      (cm ▸ matrix_linear_le_lem_816 (matrix_linear_le_lem_816 abs_le_lem_1308 (core_arithmetic_eq_lem_18588 IsIntegralExistsPred)) val_fld_632))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (core_arithmetic_prop_lem_1544 f₀ y ideal_norm_ideal_iff_lem)
    have matrix_linear_eq_lem_2184 := matrix_linear_le_lem_780 I.fr.1 y
    have de := det_eq_of_matrix_lem_126 (core_arithmetic_iff_lem_800.2 matrix_linear_eq_lem_2184.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', IsSchemesCurvesMemPred4 H θ' ∧ CoreArithmeticNs3732 H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, matrix_linear_mem_lem_180 h_step_hyp_37228 (matrix_linear_eq_lem_6340 (γ P) matrix_linear_eq_lem_2184),
      matrix_linear_le_lem_816 val_fld_632 (det_eq_lem (IsCoreArithmeticEqPred1214 I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : ConvexMeasureCellNs6 φ (coeffDef_30 p H μ A * u.map y) (coeffDef_30 p H μ A * v) θ := det_eq_lem_66 de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← matrix_eq_lem_1076 ideal_norm_ideal_iff_lem.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, h_le_hyp_10430, Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, mul_assoc (θ.map φ)])
    have h_step_hyp_30770 : IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) θ := ⟨i'.1, core_arithmetic_prop_of_abs_lem_28 w P (polynomial_rings_prop_lem_392 artinGaloisDef_260 y) IsIntegralExistsPred f' c₁⟩
    rw [ConvexMeasureCellNs6, ← mul_assoc, ← matrix_eq_zero_lem_106 (polynomial_rings_prop_lem_392 h_step_hyp_30770 φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, matrix_linear_ne_zero_lem_38⟩, mvpolyPolyDef_1280⟩ := b.un A φ y θ P l ideal_norm_ideal_iff_lem.symm h_step_hyp_30770 ideal_det_eq_lem_4 (by
      rw [← matrix_eq_lem_2368 P.1 c₁]; simpa only [one_mul] using matrix_linear_eq_lem_13306 matrix_linear_eventually_lem_124 (core_arithmetic_eq_lem_17228 (g := θ)))
    obtain ⟨t, rfl, core_arithmetic_eq_lem_19620⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := artin_galois_eq_of_prime_lem_122 M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (ideal_prime_exists_lem_8 P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (matrix_eq_zero_lem_114 matrix_linear_ne_zero_lem_38 p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact matrix_linear_eq_lem_13306 matrix_linear_ne_zero_lem_38 core_arithmetic_eq_lem_17228⟩, fun t' ⟨core_arithmetic_le_lem_1694, y2⟩ => core_arithmetic_eq_lem_19620 _ (mvpolyPolyDef_1280 _ ⟨core_arithmetic_le_lem_1694, ?_⟩)⟩
    rw [ev, core_arithmetic_le_lem_1694] at y2
    exact core_arithmetic_eq_of_det_lem_2 de y2
  · obtain ⟨f, hf, t⟩ := IsCoreArithmeticEqPred2 el complexAnalyticDef_134 hc κ core_arithmetic_eq_lem_20546 σ ((matrix_linear_eq_lem_9940 p W m U core_arithmetic_eq_lem_20546).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (polynomial_rings_prop_lem_392 b.aut π) polynomial_rings_eq_lem_4404 sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact matrix_linear_eq_lem_13306 t core_arithmetic_eq_lem_17228⟩
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
