import Proofs.CoreArithmetic.TAbelianHeightsLe
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.TCoreArithmeticEqPart5
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.T
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs3984 K A MvPowerSeries Filter Topology
open PolynomialRingsNs1684 (PolynomialRingsNs232)
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l} {P U : ArtinGaloisNs1088 e} {Δ : ArtinGaloisNs88 Λ P} {ρ : ℝ}
  {ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V} {g : CoreArithmeticNs1920 e.s.N ℂ}
end
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsCoreArithmeticExistsPred260)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red
theorem core_arithmetic_eq_lem_22358 (lx : IsPolynomialRingsExistsPred156) (matrixDef_160 : IsCoreArithmeticEqZeroPred48) : IsCoreArithmeticExistsPred388 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_19124 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := matrixDef_160 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ P Δ
  have E : WittSubspaceNs580 e := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨o, core_arithmetic_eq_lem_4396, pc⟩ := Δ.ok
  obtain ⟨f1, f2, φ, G, f, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Δ.iso
  obtain ⟨i, P₀, norm_sum_eq_lem_28, u⟩ := Δ.combinatoricsGraphDef_256
  have abelian_heights_le_lem_112 : IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := ⟨f1, fun _ _ _ => trivial⟩
  have N : cont_eq_lem_28 e.toLoc Δ.a (complex_analytic_eq_lem_4 Δ.c) Δ.F Δ.k⁻¹ := fun A _ => K.nat _ _ _ o A _ _ _ ⊤ _ _ (IsAnalyticLtPred u.1) fun i =>
    h2 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ o _ _ _ _ ⊤ _ e.artinGaloisDef_1360 Δ.a.φ (.id _) Δ.F Δ.a.G G _ (witt_subspace_eq_lem_834 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (core_arithmetic_eq_lem_4396 i).2, pc⟩ ⟨1, K.mvpoly_poly_eq_lem o (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 o.pad.1) _, (one_mul _).symm⟩ linear_recurrence_eq_lem_228
      (matrix_eq_lem_2564 linear_recurrence_eq_lem_836 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) _ (supp_coeff_eq_lem_16 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 MvPowerSeries.C (Δ.a.d i))
  clear h1 h2 w
  refine ⟨fun mvpoly_poly_le_of_submodule_lem => ?_, fun ρ U ev g v => ⟨⟨(E.polynomial_rings_eq_lem_90 (e.K.subtype.comp e.W.subtype) v.2.2.2.2.1).1.1.1, _, _, _, (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 ev).1, IsCoreArithmeticEqPred1214 f2 _,
    v.2.2.2.2.2⟩, fun r1 => ⟨fun z Q s mvpolyPolyIdealDef_138 m => ?_, fun B matrix_linear_ne_zero_of_mvpoly_poly_lem_16 constantZero abelianHeightsDef_260 complexAnalyticDef_38 => ?_⟩⟩⟩
  · have := schemes_curves_eq_lem_1018 (E.eq norm_sum_eq_lem_28 mvpoly_poly_le_of_submodule_lem ⟨mvpoly_poly_le_of_submodule_lem.1, _, _, _, (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 (e.ι.comp constantCoeff)).1, IsCoreArithmeticEqPred1214 f2 _, u⟩)
    exact ⟨e.ι.comp constantCoeff, artin_galois_eq_of_prime_lem_52 norm_sum_eq_lem_28.1 this, fun x => congrArg e.ι (constantCoeff_C x), fun j => by simp, zero_lt_one,
      (E.polynomial_rings_eq_lem_90 e.W.subtype i).2.2 e.K.subtype, matrix_linear_iff_lem_538 u this⟩
  · obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem s
    rw [pow_one] at mvpolyPolyIdealDef_138 m
    have t := artin_galois_eq_lem_8278 t p
    obtain ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, Y, -, y, -, f'⟩ := absDef K o E.coreArithmeticDef_584 ev (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) (LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 fun i z => m i fun q => z (Subtype.ext q))) linear_recurrence_eq_lem_854)
      (matrix_det_dvd_lem witt_subspace_eq_lem_3268)
    exact ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16, _, (E.on N r1 v y t f').2 Q mvpolyPolyIdealDef_138⟩
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZero
  have pd := ideal_eq_of_prime_lem_32 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 E.v B
  obtain ⟨⟨Y, y, -⟩, y'⟩ := K.ty _ _ _ o _ _ _ ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 pd (ideal_prop_lem_88 E.core_arithmetic_eq_lem_106 v (pow_ne_zero _ tensorLiouvilleDef_20) abelianHeightsDef_260 fun i => polynomial_rings_iff_of_mvpoly_poly_lem_2.2 ((complexAnalyticDef_38 i).trans (core_arithmetic_exists_lem_650 _).ge))
  obtain ⟨Z, ⟨z, fl⟩, -⟩ := (K.artinGaloisDef_1108 _ _ _ o _ _ _ ev pd).2 Y (y' Y y).1 fun i j l => by
    simpa [witt_subspace_eq_lem_3268 i j l] using Ideal.mem_span_singleton.1 ((y' Y y).2.1 i j)
  have t := (pow_three _).trans (E.tac_step_4.det_eq_lem_342 z z z)
  have q := inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t (p ^ (B + 1)))
  obtain ⟨⟨Q, s⟩, m⟩ := E.on N r1 v y (artin_galois_eq_lem_8278 t _) (schemes_curves_eq_of_det_lem_2 (by rw [mul_one, q]; exact witt_subspace_eq_lem_3268) fl (det_eq_of_matrix_lem_126 (y' Y y).1) (isUnit_det_of_left_inverse q))
  exact ⟨_, Q, _, fun i v => z i fun q => v (by simp [q]), abs_sum_mem_lem_6 t, s, m Q s⟩
theorem core_arithmetic_eq_lem_12366 (lx : IsPolynomialRingsExistsPred156) : IsInjCoeffSumExistsPred := fun D C g s => (core_arithmetic_eq_lem_19124 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s).core_arithmetic_eq_lem_240 fun _ H => ⟨H.1, by
  rintro p _ e q l P h ⟨i, c, x, j, a, f, u⟩
  have E := H.2 p e q l
  have K := E.K ⊤
  have a : IsArtinGaloisNeZeroPred6 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  have pa := schemes_curves_eq_lem_3174 (σ := Fin e.s.m) E.v
  have G := K.tac_step_4 _ _ pa.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i', f₀, co, -⟩ := e.val_fld_2590.fn _ c u.1
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : IsPolynomialRingsEqPred490 e.s.N (MvPowerSeries (Fin e.s.m) e.w.V), Z = ∑ k, Pi.single (e.s.low k).1 (X k) := ⟨_, rfl⟩
  have z : AbelianHeightsNs112 e.H e.μ ⊤ Z := fun r v => ⟨by
    rw [IsConvexMeasureExistsPred82, Finset.sum_apply] at v
    obtain ⟨k, -, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
    obtain rfl : r = e.s.low k := by_contra fun q => v (Pi.single_eq_of_ne q _)
    have := e.hH.2.2 (e.s.low k); rw [(e.s.low k).2] at this; omega, trivial⟩
  have t := (pow_three _).trans (G.det_eq_lem_342 z z z)
  obtain ⟨ψ, Y, -, y, ay, fl⟩ := absDef K (IsAnalyticLtPred u.1) (ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 pa) (MvPowerSeries.C.comp x)
    (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 G (schemes_curves_eq_zero_lem_18 (artin_galois_eq_lem_8278 t p)) fun _ _ => trivial) (polynomial_rings_prop_lem_392 a MvPowerSeries.C)) (matrix_det_dvd_lem (IsCoreArithmeticEqPred1214 f _))
  have key : ∀ {A : Type} [CommRing A] (τ : _ →+* A) (ι : e.w.V →+* A), τ.comp MvPowerSeries.C = ι →
      SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 c) (Ideal.span {(p : A)}) (ι.comp x) (τ.comp ψ) (Y.map τ) ∧
      CoreArithmeticNs3732 e.H e.μ (ex e.H (-((p : A) • τ ∘ Z)) * j.map ι * (Y.map τ)⁻¹) := by
    rintro A _ τ _ rfl
    have := IsCoreArithmeticEqPred1214 fl τ
    rw [Matrix.map_mul, Matrix.map_mul, sum_iff_lem_76 (det_eq_of_matrix_lem_126 ay), G.linear_recurrence_eq_lem_504, show τ ∘ (-(_ • Z)) = -((p : A) • τ ∘ Z) by funext i; simp] at this
    exact ⟨witt_subspace_eq_of_ideal_lem_12 τ y (ideal_le_lem_10 τ), this⟩
  refine ⟨i', fun r => ψ (f₀ r), (injective_iff_map_eq_zero (mulVecLin _)).2 fun w hw => ?_, fun ev Q y' F mvpolyPolyIdealDef_138 r => ?_⟩
  · obtain ⟨sumDef_200, linear_recurrence_eq_lem_96⟩ := key constantCoeff (.id _) constantCoeff_comp_C
    rw [show constantCoeff ∘ Z = 0 by funext i; simp [IsConvexMeasureExistsPred82, Pi.single_apply, apply_ite constantCoeff], smul_zero, neg_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem,
      one_mul, show j.map (RingHom.id _) = j from rfl] at linear_recurrence_eq_lem_96
    have a0 := polynomial_rings_prop_lem_392 ay constantCoeff
    have := matrix_linear_le_lem_816 (det_eq_lem linear_recurrence_eq_lem_96 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 a (linear_recurrence_eq_lem_872 a0)))) f
    rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (det_eq_of_matrix_lem_126 a0), nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 a)] at this
    have x0 := K.core_arithmetic_eq_lem_5498 (IsAnalyticLtPred u.1) E.coreArithmeticDef_584 sumDef_200.1 sumDef_200 this
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors e.w.V) w
    choose v core_arithmetic_eq_lem_15176 using hb
    let d : MvPowerSeries (Fin e.s.m) e.w.V →+ e.w.V := .mk' (fun G => ∑ k, constantCoeff (pderiv k G) * v k) fun _ _ => by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    have L : MatrixLinearNs380 constantCoeff d := fun _ _ => by
      simp only [d, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    obtain ⟨s, s1, s2⟩ := e.val_fld_2590.eta _ c u.1 i' f₀ co
    have d0 := polynomial_rings_eq_zero_of_inj_lem_4 (x := constantCoeff.comp ψ) E.v s s1 s2 (d := d.comp ψ.toAddMonoidHom)
      (fun a b => (congrArg d (map_mul ψ a b)).trans (L _ _)) fun r => Subtype.val_injective (by
        have := congrArg (b.1 • ·) (congrFun hw r)
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, Finset.smul_sum, ← mul_smul_comm, ← core_arithmetic_eq_lem_15176] at this
        simpa [d, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, -coeff_zero_eq_constantCoeff] using this)
    obtain ⟨core_arithmetic_le_lem_1694, f1⟩ := key L.polynomial_rings_exists_lem_14 (TrivSqZeroExt.inlHom _ _) (RingHom.ext fun r => TrivSqZeroExt.ext (constantCoeff_C r)
      (show d _ = 0 by simp [d]))
    have pd := ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 (schemes_curves_eq_lem_154 E.v)
    rw [show L.polynomial_rings_exists_lem_14.comp ψ = (TrivSqZeroExt.inlHom _ _).comp x from RingHom.ext fun r => TrivSqZeroExt.ext
      (DFunLike.congr_fun x0 r).symm (d0 r)] at core_arithmetic_le_lem_1694
    rw [(K.ty _ _ _ (IsAnalyticLtPred u.1) _ _ _ _ _ pd core_arithmetic_le_lem_1694.1).1.unique core_arithmetic_le_lem_1694 (K.mvpoly_poly_eq_lem (IsAnalyticLtPred u.1) pd _), inv_one, mul_one, ← smul_neg] at f1
    have := ((K.artinGaloisDef_1108 _ _ _ (IsAnalyticLtPred u.1) _ _ _ ((TrivSqZeroExt.inlHom _ _).comp x) pd).2 1 linear_recurrence_eq_lem_854 fun i j l => by
      rw [witt_subspace_eq_lem_3268 i j l]; exact dvd_zero _).unique (y₁ := -(L.polynomial_rings_exists_lem_14 ∘ Z)) (y₂ := 0) ⟨fun i q => z i fun v => q (by simp [v]), by
        rw [one_mul]; exact linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 f _) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a _)).isRegular f1⟩ ⟨fun _ q => (q rfl).elim, by
        rw [smul_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, one_mul]; exact witt_subspace_eq_lem_3268⟩
    refine funext fun k => (smul_eq_zero.1 ((core_arithmetic_eq_lem_15176 k).symm.trans ?_)).resolve_left (nonZeroDivisors.coe_ne_zero b)
    have : d (Z (e.s.low k)) = 0 := congrArg TrivSqZeroExt.snd (neg_eq_zero.1 (congrFun this (e.s.low k)))
    simpa [d, IsConvexMeasureExistsPred82, Pi.single_apply, Subtype.val_inj, pderiv_X, apply_ite constantCoeff] using this
  · obtain ⟨core_arithmetic_le_lem_1694, f1⟩ := key ev.toRingHom (.id _) (RingHom.ext ev.commutes)
    obtain ⟨F₀, o, -⟩ := core_arithmetic_exists_lem_144 E.core_arithmetic_eq_lem_106 dvd_rfl r ((E.mk' (artin_galois_eq_lem_8278 (by rw [matrix_eq_zero_lem_38, t, Matrix.map_zero _ (map_zero _)]) _) i a f u core_arithmetic_le_lem_1694 f1).2 Q (by
        convert mvpolyPolyIdealDef_138 using 1; funext i; simp [IsConvexMeasureExistsPred82, Pi.single_apply, apply_ite ev, Finset.mul_sum, apply_ite Subtype.val]))
    exact ⟨(co _ _ _ o).1.2.1, fun r => ((co _ _ _ o).2 r).symm⟩⟩
theorem core_arithmetic_eq_lem_21318 : IsCoreArithmeticEqPred1966 := fun _ _ _ lx artin_galois_eq_lem_4584 polynomial_rings_eq_lem_7060 artin_galois_eq_lem_838 artin_galois_eq_lem_7156 core_arithmetic_eq_lem_14464 _ _ _ D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_19124 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_14464 g.toPolynomialRingsNs1658
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l M k P h y F z w L ⟨i, c₀, x₀, j₀, a₀, f₀, u₀⟩ r matrix_linear_le_lem_2338 ln
  have E : WittSubspaceNs580 e := h1 p e rfl (by omega)
  replace h2 := h2 p e.toLoc rfl (by omega)
  clear h1 core_arithmetic_eq_lem_14464 l c0
  have h3 := E.core_arithmetic_eq_lem_106
  have bs := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨F₁, h_eq_hyp_7248, rfl⟩ := core_arithmetic_exists_lem_144 h3 L.2.1 r u₀
  obtain ⟨g, coreArithmeticDef_2634, ξ, F₀, matrix_linear_mem_lem_2394, hξ⟩ := e.tac_step_26.2.2.2.polynomial_rings_iff_lem_290 p combinatorics_graph_prop_lem_2 e.fix.1 e.w y (matrix_linear_eq_lem_3546 h_eq_hyp_7248)
  obtain ⟨c, polynomial_rings_eq_of_matrix_lem_166, ι, x, hx, ht, -, on⟩ := e.val_fld_2590.cont_mem_lem_26 g coreArithmeticDef_2634 (ξ.codRestrict e.w.V hξ) y F₀ matrix_linear_mem_lem_2394
  have o : c.ArtinGaloisNs2186 x y F₀ := (on _ _ _).2 (hx ▸ matrix_linear_mem_lem_2394)
  have lo := lx D _ _ _ (matrix_iff_lem_40 o)
  obtain ⟨q, -, rfl⟩ := core_arithmetic_eq_lem_3952 lx (matrix_iff_lem_40 o) (matrix_iff_lem_40 h_eq_hyp_7248)
  rw [← Matrix.mul_assoc _ q] at r ln
  have u := r.2.elim fun _ v => matrix_linear_exists_lem_586 polynomial_rings_eq_of_matrix_lem_166 v.2 (matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 L.2.1 v.1) r.1) o
  obtain ⟨j, a, f, v⟩ := E.val_mem_lem u u₀
  rw [v, mul_assoc, show j₀.map _ * IsNormLePred22 e j = _ from (map_mul (IsNormLePred22 e) _ _).symm] at r ln u
  replace a := linear_recurrence_eq_lem_954 (Λ := ⊤) ⟨a₀, fun _ _ _ => trivial⟩ a
  replace f := matrix_linear_le_lem_816 f₀ f
  generalize j₀ * j = j at r ln u a f
  obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem matrix_linear_le_lem_2338
  have t' := schemes_curves_eq_zero_lem_66 (linear_recurrence_eq_lem_872 a) t
  replace ln : CoreArithmeticNs1946 e.toPolynomialRingsNs1658 F₀ (polynomial_rings_eq_lem_2610 e ((p : e.w.V) ^ 1 • j⁻¹ *ᵥ Z)) w := ⟨(abs_sum_mem_lem_6 t').1, ln.2.mono fun ζ m => matrix_iff_lem_108.1 (by
    have := core_arithmetic_prop_lem_3518 lx (matrix_iff_lem_108.2 m) (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a) e.w.V.subtype).1 (IsCoreArithmeticEqPred1214 (det_eq_lem f (det_eq_of_matrix_lem_126 a)) _)
    rwa [← Matrix.mul_assoc h⁻¹, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), ← Matrix.mul_assoc,
      schemes_curves_lt_lem_112 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a) _), mulVec_neg, mulVec_smul, linear_recurrence_eq_lem_50, mulVec_smul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ F₀,
      show j⁻¹.map _ * IsNormLePred22 e j = _ from (map_mul (IsNormLePred22 e) _ _).symm, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), map_one, Matrix.one_mul] at this)⟩
  rw [pow_one] at ln ⊢
  obtain ⟨ψ, rfl, -, IsSubmoduleMatrixMatrixIffPred, h_bij_eq_hyp⟩ := h2 c.R (complex_analytic_eq_lem_4 c) x _ (IsAnalyticLtPred polynomial_rings_eq_of_matrix_lem_166) t'
  clear h2 u₀ h_eq_hyp_7248 v
  obtain ⟨ψ', a1, a2, h_step_hyp_49132, sumDef_528⟩ := artin_galois_eq_lem_7156 D C e.toPolynomialRingsNs1658 _ _ g ξ y F₀ _ w matrix_linear_mem_lem_2394 ln
  have a0 : ∀ r, ((ψ (ι r)).map e.w.V.subtype).constantCoeff = ξ r := fun r => congrArg Subtype.val (DFunLike.congr_fun hx r)
  obtain rfl := artin_galois_eq_lem_838 D C e.toPolynomialRingsNs1658 _ _ g _ ψ' _ (fun r => (a0 r).trans (a1 r).symm) (fun b => (IsAbelianHeightsLePred24 _ (map_isIntegral_int g.o
    (NumberField.RingOfIntegers.isIntegral b))).trans ((congrArg _ (a0 _)).trans (a2 b).symm)) (matrix_linear_eq_of_matrix_lem_218 E.tac_step_4 _ ι ht IsSubmoduleMatrixMatrixIffPred) h_step_hyp_49132
  have co : CoreArithmeticNs3762.SchemesCurvesNs6 c g.i (ι ∘ g.f) := fun x y F o => by
    obtain ⟨m, -, v, -⟩ := g.fr _ _ _ ((on _ _ _).1 o)
    have z : C.θ 3 y g.i ≠ 0 := fun z => bs.model.ne y m (funext fun j => (v j).symm.trans (mul_eq_zero_of_right _ z))
    have v : ∀ j, (x (ι (g.f j)) : ℂ) = _ := fun j => eq_div_of_mul_eq z (v j)
    exact ⟨⟨m, z, fun j => v j ▸ Subtype.property _, g.polynomial_rings_prop_of_mvpoly_poly_lem_412.imp fun T b => ⟨b.1, fun j m => v j ▸
      (e.w.V.valuation_eq_one_iff _).1 ((b.2 j m).map (x.comp ι))⟩⟩, v⟩
  have nb : ∀ ev : PowerSeries e.w.V →ₐ[e.w.V] e.w.V, (∃ Q, MatrixLinearProductsNs P h ((ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z)) Q) ∧
      ∀ Q, MatrixLinearProductsNs P h ((ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z)) Q → ∃ h', ArtinGaloisNs1958 Q c (ev.toRingHom.comp ψ) h' := fun ev => by
    obtain ⟨Y, y, f'⟩ := h_bij_eq_hyp ev
    rw [show (ev .X).1 • polynomial_rings_eq_lem_2610 e ((p : e.w.V) • Z) = polynomial_rings_eq_lem_2610 e ((ev .X * p) • Z) from funext fun _ => (mul_assoc _ _ _).symm]
    exact (E.mk' (artin_galois_eq_lem_8278 t _) i a f u y (schemes_curves_eq_of_det_lem_2 (by
      rwa [mul_assoc, schemes_curves_lt_lem_112 a, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a), one_mulVec, ← mul_assoc, inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t _),
        one_mul]) f' (det_eq_of_matrix_lem_126 (CoreArithmeticNs3984.T.polynomial_rings_eq_lem_90 E.v (E.K ⊤) (IsAnalyticLtPred polynomial_rings_eq_of_matrix_lem_166) ⟨p, core_arithmetic_eq_lem_21396 h3, y⟩).1) (isUnit_det_of_left_inverse (inj_eq_lem_154 E.tac_step_4 (artin_galois_eq_lem_8278 t' _))))).imp_right
      fun m Q s => ⟨_, m Q s⟩
  have val := fun n f => E.sumDef_340 (k := k) (n := n) (f := f) artin_galois_eq_lem_4584 (σ := Unit) L u co
  choose Q hQ using fun ev => (nb ev).1
  choose y' F' hy using fun ev => core_arithmetic_exists_lem_284 h3 L r (hQ ev).1.1
  choose h' hh using fun ev => (nb ev).2 _ (hQ ev)
  have ideal_norm_ideal_iff_lem := fun ev => (core_arithmetic_exists_lem_144 h3 L.2.1 (hy ev) (hh ev)).elim fun _ o => co _ _ _ o.1
  obtain rfl := lo.1 (w 0) (zero_smul ℂ (polynomial_rings_eq_lem_2610 e _) ▸ ln.2.self_of_nhds)
  have matrix_linear_eq_lem_6810 : ∀ f ∈ D.IsNormAbsExistsPred8, AnalyticAt ℂ (fun ζ => f (w ζ)) 0 := fun f ⟨⟨φ, d, v⟩, _⟩ =>
    have n := ((lo.2.2.2.2 _ ln.1).2 w ln).1.eventually_analyticAt.and ln.2
    ((d.comp (fun _ m => m.1.differentiableAt.differentiableWithinAt) fun ζ m => ⟨_, m.2.1, rfl⟩).analyticAt n).congr
      (n.mono fun ζ m => (v _ m.2.1).symm)
  refine ⟨g.i, (co _ _ _ o).1, fun n φ polynomial_rings_iff_lem_218 => ?_⟩
  obtain ⟨S, hS⟩ := val n φ polynomial_rings_iff_lem_218
  let e0 : PowerSeries e.w.V →ₐ[e.w.V] e.w.V := ⟨PowerSeries.constantCoeff, PowerSeries.constantCoeff_C⟩
  exact ⟨S, core_arithmetic_prop_lem_3250 artin_galois_eq_lem_4584 polynomial_rings_eq_lem_7060 s L E.v matrix_linear_eq_lem_6810 (ln.2.mono fun _ m => m.1) (co _ _ _ o).1.2.1 (ρ := fun j => ψ (ι (g.f j))) sumDef_528 ideal_norm_ideal_iff_lem (fun n f polynomial_rings_iff_lem_218 =>
    (val n f polynomial_rings_iff_lem_218).imp fun T hT => ⟨(hT e0 P _ _ _ (matrix_linear_le_lem_1102 h3 (hQ e0).1.1 (schemes_curves_eq_lem_772 h3 (hQ e0).1.1)) u r).2, fun ev =>
      (hT ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2⟩) polynomial_rings_iff_lem_218 fun ev => (hS ev _ _ _ _ (hQ ev).1.1 (hh ev) (hy ev)).2,
    fun ev Q y F s v => ((nb ev).2 Q s).elim fun _ b => hS ev Q _ y F s.1.1 b v⟩
end PureShimura.CoreArithmeticNs1968.T
