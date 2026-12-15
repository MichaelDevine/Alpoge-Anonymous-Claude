import Proofs.SchemesCurves.MatrixLinearNs1352ConvexMeasureNs1340
import Proofs.SchemesCurves.MatrixLinearNs1352SepLogCardSum
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
open CoreArithmeticNs1734 CoreArithmeticNs1734.MatrixLinearNs1352 Polynomial
open MvPowerSeries (constantCoeff)
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {W : Type} [CommRing W] {U : SchemesCurvesNs794 p W m}

variable (U) in
def MatrixLinearNs612 (θ : U.S →+* MatrixLinearNs1250 m W) : Prop := U.WittSubspaceNs304 (constantCoeff.comp θ) θ
variable (U) in
def CoreArithmeticNs3170 (𝓡 : (U.S →+* MatrixLinearNs1250 m W) → MatrixLinearNs1250 m W → Prop) : Prop := ∃ (h : U.S) (V : SchemesCurvesNs794 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ MatrixLinearNs2814 U V π ∧ ∀ θ u, 𝓡 θ u → MatrixLinearNs612 U θ → IsUnit (θ h) → ∃ θ' : V.S →+* MatrixLinearNs1250 m W, θ'.comp π = θ ∧ θ' y = u
variable {𝓡 : (U.S →+* MatrixLinearNs1250 m W) → MatrixLinearNs1250 m W → Prop}

theorem MatrixLinearNs612.IsAbsExistsPred10 (e2 : IsDetNeZeroPred8) (w : SchemesCurvesNs410 p W) (d : U.AbelianHeightsNs490) {θ} (h : MatrixLinearNs612 U θ) : IsSaturated p θ := fun a ha => by
  obtain ⟨s, s1, s2⟩ := (e2 p W m U w _ (show (constantCoeff.comp θ).comp U.j = _ by
    rw [RingHom.comp_assoc, h.1]; exact MvPowerSeries.constantCoeff_comp_C)).2 θ h a 0
    (Ideal.span_mono (by simp) (mem_span_singleton.2 ha))
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 s2
  by_contra h
  refine prime_dvd_lem d (a := s) (fun h' => ideal_prime_dvd_lem w.2.2.1.isPrime ?_) h ⟨x, by linear_combination -e⟩
  have := map_dvd (constantCoeff.comp θ) h'
  rw [map_natCast] at this
  exact this.trans s1.dvd

theorem CoreArithmeticNs3170.convex_measure_prop_of_measurable_lem (d : U.AbelianHeightsNs490) {α : Type} {s : Set α} (hs : s.Finite) (𝓢 : α → (U.S →+* MatrixLinearNs1250 m W) → MatrixLinearNs1250 m W → Prop)
    (h : ∀ a ∈ s, CoreArithmeticNs3170 U (𝓢 a)) (c : ∀ θ u, 𝓡 θ u → MatrixLinearNs612 U θ → ∃ a ∈ s, 𝓢 a θ u) : CoreArithmeticNs3170 U 𝓡 := by
  haveI := hs.fintype
  choose g V π y h1 h2 h3 using fun a : s => h a a.2
  refine ⟨∏ a, g a, coreArithmeticDef_34 V, RingHom.pi π, y, Finset.prod_induction _ (fun x => ¬ (p : U.S) ∣ x) (fun _ _ => prime_dvd_lem d) (ideal_prime_dvd_lem d)
    fun a _ => h1 a, ⟨RingHom.ext fun x => funext fun a => RingHom.congr_fun (h2 a).1 x, fun i => funext fun a => (h2 a).2 i⟩,
    fun θ u a b e => ?_⟩
  obtain ⟨i, hi, a⟩ := c θ u a b
  obtain ⟨θ', e1, e2⟩ := h3 ⟨i, hi⟩ θ u a b (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))) e)
  exact ⟨θ'.comp (Pi.evalRingHom (fun a => (V a).S) ⟨i, hi⟩), e1, e2⟩

theorem CoreArithmeticNs3170.pull (w : SchemesCurvesNs410 p W) (d : U.AbelianHeightsNs490) {V : SchemesCurvesNs794 p W m} {π} (hm : MatrixLinearNs2814 U V π) {h : U.S} (h0 : ¬ (p : U.S) ∣ h)
    (norm_sum_eq_lem_28 : ∀ b, ¬ (p : V.S) ∣ b → ∃ a c, ¬ (p : U.S) ∣ a ∧ (p : V.S) ∣ π a - b * c) {𝓢} (g : CoreArithmeticNs3170 V 𝓢)
    (c : ∀ θ u, 𝓡 θ u → IsUnit (θ h) → ∃ θ' : V.S →+* MatrixLinearNs1250 m W, θ'.comp π = θ ∧ 𝓢 θ' u) : CoreArithmeticNs3170 U 𝓡 := by
  obtain ⟨b, V', π', y, h1, h2, h3⟩ := g
  obtain ⟨a, x, a0, e⟩ := norm_sum_eq_lem_28 b h1
  refine ⟨h * a, V', π'.comp π, y, prime_dvd_lem d h0 a0, schemes_curves_eq_lem_3806 hm h2, fun θ u r X un => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at un
  obtain ⟨θ', rfl, r'⟩ := c θ u r un.1
  replace e := map_dvd θ' e
  rw [map_natCast, map_sub, map_mul] at e
  obtain ⟨h_step_hyp_31820, rfl, e2⟩ := h3 θ' u r' ⟨by rw [← hm.1]; exact X.1, rfl, fun i => by rw [← hm.2]; exact X.2.2 i⟩
    (isUnit_of_mul_isUnit_left (val_mem_lem_76 (IsWittSubspaceLtPred2 w.2.1).2 un.2 e))
  exact ⟨h_step_hyp_31820, rfl, e2⟩

def ArtinGaloisNs2632 (N : ℕ) (P : U.S[X]) (y : U.S) (n : ℕ) (θ : U.S →+* MatrixLinearNs1250 m W) (u : MatrixLinearNs1250 m W) : Prop :=
  P.eval₂ θ u = 0 ∧ ¬ (p : MatrixLinearNs1250 m W) ^ N ∣ P.derivative.eval₂ θ u ∧ (p : MatrixLinearNs1250 m W) ^ n ∣ u - θ y

variable (el : IsIdealExistsPred70) (ex : IsArtinGaloisExistsPred496) (e1 : IsAbsSumLePred38) (e2 : IsDetNeZeroPred8) (w : SchemesCurvesNs410 p W) (d : U.AbelianHeightsNs490)

include e1 e2 w d in
theorem ArtinGaloisStruct12 (N : ℕ) (P : U.S[X]) (y : U.S) : CoreArithmeticNs3170 U (ArtinGaloisNs2632 N P y N) := by
  by_cases h : ∃ θ u, ArtinGaloisNs2632 N P y N θ u ∧ MatrixLinearNs612 U θ
  swap
  · exact .convex_measure_prop_of_measurable_lem d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) fun θ u a b => (h ⟨θ, u, a, b⟩).elim
  obtain ⟨val_fld_6330, u₀, ⟨a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := h
  have coeffDef_22 : MatrixLinearNs1720 p (MatrixLinearNs1250 m W) := IsWittSubspaceLtPred2 w.2.1
  have n1 : ¬ (p : U.S) ^ N ∣ P.derivative.eval y := fun e => a2 (by
    have a := map_dvd val_fld_6330 e
    have b := a3.trans (sub_dvd_eval_sub u₀ (val_fld_6330 y) (P.derivative.map val_fld_6330))
    rw [eval_map, eval_map, eval₂_hom] at b
    rw [map_pow, map_natCast] at a
    simpa using dvd_add a b)
  obtain ⟨a, c, hc, c0⟩ := schemes_curves_exists_lem_226 ⟨N, n1⟩
  obtain ⟨r, rfl⟩ : ∃ r, N = a + r + 1 := Nat.exists_eq_add_of_lt (not_le.1 fun e => n1 (hc ▸ (pow_dvd_pow _ e).mul_right c))
  obtain ⟨H, hH⟩ := binomExpansion (P.map C) (C y) (C ((p : U.S) ^ (a + r + 1)) * X)
  have T : ∀ (θ : U.S →+* MatrixLinearNs1250 m W) v, P.eval₂ θ (θ y + p ^ (a + r + 1) * v) = θ (P.eval y) +
      p ^ (a + (a + r + 1)) * (θ c * v + p * (C ((p : U.S) ^ r) * H * X ^ 2).eval₂ θ v) := fun θ v => by
    have := congrArg (eval₂ θ v) hH
    rw [derivative_map, eval_map, eval_map, eval_map, eval₂_hom, eval₂_hom, hc, ← comp, eval₂_comp] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] at this ⊢
    simp only [map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  generalize C ((p : U.S) ^ r) * H * X ^ 2 = Q at T
  obtain ⟨b, hb⟩ : (p : U.S) ^ (a + (a + r + 1)) ∣ P.eval y := abs_dvd_lem_8 (polynomial_rings_le_lem_1128.IsAbsExistsPred10 e2 w d) coeffDef_22.1 _ (by
    obtain ⟨v, e⟩ := a3
    rw [sub_eq_iff_eq_add'.1 e, T, add_eq_zero_iff_eq_neg] at a1
    rw [a1, dvd_neg]; exact dvd_mul_right _ _)
  obtain ⟨V, π, hm, un, -, -, hV⟩ := (e1 p W m U w).2.2.2.2.1 c
  obtain ⟨c', hc'⟩ := un.exists_right_inv
  obtain ⟨v₀, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_exists_lem_834 V.pad.2 (fun (v : Unit → V.S) _ => -c' * (π b + p * Q.eval₂ π (v ()))) fun k v v' z _ => by
    have := (ideal_iff_lem_68.1 (z ())).trans (sub_dvd_eval_sub _ _ (Q.map π))
    rw [eval_map, eval_map] at this
    rw [ideal_iff_lem_68, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact (mul_dvd_mul_left _ this).mul_left _
  refine ⟨c, V, π, π y + p ^ (a + r + 1) * v₀ (), c0, hm, ?_⟩
  rintro θ u ⟨mvpoly_poly_eq_lem_1986, -, v, e⟩ - un
  obtain ⟨θ', rfl, -⟩ := hV _ θ coeffDef_22.2 un
  refine ⟨θ', rfl, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e] at mvpoly_poly_eq_lem_1986 ⊢
  rw [T, hb, map_mul, map_pow, map_natCast, ← mul_add, (coeffDef_22.1.pow _).left.mul_left_eq_zero_iff] at mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_4406 := congrArg θ' (congrFun core_arithmetic_eq_lem_15176 ())
  have polynomial_rings_eq_lem_3516 := congrArg θ' hc'
  simp only [map_mul, map_add, map_neg, map_natCast, map_pow, hom_eval₂, map_one, RingHom.comp_apply] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 un ⊢
  obtain ⟨s, hs⟩ := sub_dvd_eval_sub (θ' (v₀ ())) v (Q.map (θ'.comp π))
  rw [eval_map, eval_map] at hs
  have polynomial_rings_exists_lem_690 : IsUnit (θ' (π c) + p * s) := val_mem_lem_76 coeffDef_22.2 un ⟨-s, by ring⟩
  rw [sub_eq_zero.1 (polynomial_rings_exists_lem_690.mul_right_eq_zero.1 (show _ * (θ' (v₀ ()) - v) = 0 by
    linear_combination -mvpoly_poly_eq_lem_1986 - p * hs - θ' (π c) * polynomial_rings_eq_lem_4406 - (θ' (π b) + p * eval₂ (θ'.comp π) (θ' (v₀ ())) Q) * polynomial_rings_eq_lem_3516))]

include el ex e1 e2 w d in
theorem matrix_linear_eq_lem_192 (N n : ℕ) (ih : ∀ V : SchemesCurvesNs794 p W m, V.AbelianHeightsNs490 → ∀ P y, CoreArithmeticNs3170 V (ArtinGaloisNs2632 N P y (n + 1))) (P : U.S[X]) (y : U.S) :
    CoreArithmeticNs3170 U (ArtinGaloisNs2632 N P y n) := by
  have coeffDef_22 : MatrixLinearNs1720 p (MatrixLinearNs1250 m W) := IsWittSubspaceLtPred2 w.2.1
  set Q := P.comp (C y + C ((p : U.S) ^ n) * X) with hQ
  have ev : ∀ (F : U.S[X]) (θ : U.S →+* MatrixLinearNs1250 m W) v, (F.comp (C y + C ((p : U.S) ^ n) * X)).eval₂ θ v =
      F.eval₂ θ (θ y + p ^ n * v) := fun F θ v => by
    rw [eval₂_comp, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, map_pow, map_natCast]
  by_cases CoreArithmeticNs3418 : Q = 0
  · refine .convex_measure_prop_of_measurable_lem d (Set.finite_empty (α := Unit)) (fun _ _ _ => False) (fun _ h => h.elim) ?_
    rintro θ u ⟨-, a, v, e⟩ -
    have := congrArg (fun F => (derivative F).eval₂ θ v) CoreArithmeticNs3418
    simp only [hQ, derivative_comp, derivative_add, derivative_C, derivative_C_mul_X, zero_add, eval₂_mul, eval₂_C, ev,
      derivative_zero, eval₂_zero] at this
    rw [map_pow, map_natCast, (coeffDef_22.1.pow _).left.mul_left_eq_zero_iff, ← sub_eq_iff_eq_add'.1 e] at this
    exact (a (this ▸ dvd_zero _)).elim
  obtain ⟨a, Q₁, h1, h2⟩ := schemes_curves_exists_lem_226 (π := C (p : U.S)) (x := Q) ((prime_le_lem_88 U.pad (leadingCoeff_ne_zero.2 CoreArithmeticNs3418)).imp fun k h e =>
    h (by rw [← C_pow, C_dvd_iff_dvd_coeff] at e; exact e _))
  obtain ⟨k, _, _, _, q, hq⟩ := tensor_liouville_le_lem_2 w
  haveI := Fact.mk w.1
  haveI := (e1 p W m U w).1
  haveI : IsDomain (MatrixLinearNs1250 m k) := NoZeroDivisors.to_isDomain _
  have ρ := hq.sumDef_340 (m := m)
  have CoreArithmeticNs1878 : Q₁.map (mvpolyPolyMvpolyDef_106 p _) ≠ 0 := fun e => h2 ((C_dvd_iff_dvd_coeff _ _).2 fun i => (ideal_exists_lem_48.2 _).1 (by
    rw [← coeff_map, e, coeff_zero]))
  refine .convex_measure_prop_of_measurable_lem d (s := {I : Ideal (U.S ⧸ polynomial_rings_eq_lem_4420 p U.S)[X] | (I.IsPrime ∧ Q₁.map (mvpolyPolyMvpolyDef_106 p _) ∈ I ∧ ∀ c, C c ∈ I → c = 0) ∧ ∃ G ∈ I, derivative G ∉ I})
    ((ideal_prime_abs_eq_zero_lem CoreArithmeticNs1878).subset fun I h => h.1) (fun I θ u => ArtinGaloisNs2632 N P y n θ u ∧ ∃ (v : _) (g : U.S ⧸ polynomial_rings_eq_lem_4420 p U.S →+* MatrixLinearNs1250 m k), u = θ y + p ^ n * v ∧
      g.comp (mvpolyPolyMvpolyDef_106 p _) = (MvPowerSeries.map q).comp θ ∧ ∀ r ∈ I, r.eval₂ g (MvPowerSeries.map q v) = 0) ?_ fun θ u r X => ?_
  · rintro I ⟨⟨_, -, core_arithmetic_le_lem_2850⟩, G, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩
    obtain ⟨T, _, _, f, x, s, f1, s0, f2, linear_recurrence_eq_lem_228⟩ := schemes_curves_eq_of_ideal_deriv_lem core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792
    obtain ⟨B, _, i, t, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ex p _ T f U.pad.1 f1
    have ht : ConvexMeasureNs1340 p t := ⟨polynomial_rings_eq_lem_4406, fun x => by rw [← RingHom.mem_ker, polynomial_rings_eq_lem_3516, mem_span_singleton]⟩
    have measurableDef_2 : SchemesCurvesNs418 p i := (schemes_curves_eq_lem_1342 ideal_exists_lem_48 ht).2 ⟨f, f1, polynomial_rings_exists_lem_690.symm⟩
    obtain ⟨x, rfl⟩ := polynomial_rings_eq_lem_4406 x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine .pull w d (V := ext U i mvpoly_poly_eq_lem_1986 measurableDef_2) (π := i) ⟨rfl, fun _ => rfl⟩ (mt (ideal_exists_lem_48.2 s).2 s0) (fun (b : B) matrix_linear_eq_lem_4104 => ?_)
      (ih _ (show (polynomial_rings_eq_lem_4420 p B).IsPrime from polynomial_rings_eq_lem_3516 ▸ RingHom.ker_isPrime t) (P.map i) (i y + (p : B) ^ n * x)) ?_
    · obtain ⟨a, a0, c, e⟩ := f2 _ (mt (ht.2 b).1 matrix_linear_eq_lem_4104)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, rfl⟩ := polynomial_rings_eq_lem_4406 c
      exact ⟨a, c, mt (ideal_exists_lem_48.2 a).2 a0, ht.eq.1 ((RingHom.congr_fun polynomial_rings_exists_lem_690 a).trans (e.trans (map_mul t _ _).symm))⟩
    · rintro θ _ ⟨⟨r1, r2, -⟩, v, g, rfl, g1, g2⟩ un
      obtain ⟨g', rfl, artin_galois_eq_lem_10278⟩ := linear_recurrence_eq_lem_228 _ g _ ((RingHom.congr_fun g1 s).symm ▸ un.map (MvPowerSeries.map q) :) g2
      obtain ⟨θ', t1, rfl⟩ := schemes_curves_eq_of_prime_lem el w.1 mvpoly_poly_eq_lem_1986 measurableDef_2 coeffDef_22.2 ρ θ (g'.comp t) (by rw [RingHom.comp_assoc, polynomial_rings_exists_lem_690]; exact g1)
      refine ⟨θ', rfl, (eval₂_map i θ' _).trans r1, fun e => r2 ?_, ?_⟩
      · rw [← eval₂_map, ← derivative_map]; exact e
      · show _ ∣ θ' (i y) + _ - θ' (i y + (p : B) ^ n * x)
        rw [map_add, map_mul, map_pow, map_natCast, add_sub_add_left_eq_sub, ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ (ρ.eq.1 (artin_galois_eq_lem_10278.symm.trans (RingHom.congr_fun t1 x).symm))
  · obtain ⟨v, e⟩ := r.2.2
    rw [sub_eq_iff_eq_add'] at e
    obtain ⟨g, g1⟩ := (ideal_exists_lem_48 (p := p)).computable_abs_exists_lem ((MvPowerSeries.map q).comp θ) ρ.mvpoly_poly_eq_lem_20
    have z : (Q₁.map (mvpolyPolyMvpolyDef_106 p _)).eval₂ g (MvPowerSeries.map q v) = 0 := by
      have := r.1
      rw [e, ← ev, ← hQ, h1, eval₂_mul, eval₂_pow, eval₂_C, map_natCast, (coeffDef_22.1.pow _).left.mul_left_eq_zero_iff] at this
      rw [eval₂_map, g1, ← hom_eval₂, this, map_zero]
    refine ⟨RingHom.ker (eval₂RingHom g (MvPowerSeries.map q v)), ⟨⟨RingHom.ker_isPrime _, z, fun c h => ?_⟩, ?_⟩,
      r, v, g, e, g1, fun _ h => h⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact (ideal_exists_lem_48.2 c).2 (X.IsAbsExistsPred10 e2 w d c ((ρ.2 _).1 ((RingHom.congr_fun g1 c).symm.trans ((eval₂_C g (MvPowerSeries.map q v)).symm.trans h))))
    · obtain ⟨f, f1, f2⟩ := (schemes_curves_eq_lem_1342 hq.matrix_linear_eq_of_mvpoly_poly_lem_274 ideal_exists_lem_48).1 U.measurableDef_2
      have linear_recurrence_eq_lem_228 : ∀ x, g (f (MvPolynomial.map q x)) = MvPowerSeries.map q (θ (MvPolynomial.eval₂Hom U.j U.t x)) := fun x =>
        (congrArg g (RingHom.congr_fun f2 x)).trans (RingHom.congr_fun g1 _)
      obtain ⟨P₀, P0, hP⟩ := schemes_curves_ne_zero_lem_86 f1 g _ CoreArithmeticNs1878 z
      obtain ⟨G, CoreArithmeticNs3954, G2⟩ := mvpoly_poly_deriv_ne_zero_lem_30 (p := p) (MvPowerSeries.pderiv (R := k)) (fun i => g (f (.X i))) (fun i j => by
        rw [← MvPolynomial.map_X q, linear_recurrence_eq_lem_228, MvPolynomial.eval₂Hom_X', X.2.2, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
          map_add, MvPowerSeries.pderiv_C, zero_add, MvPowerSeries.pderiv_X, Pi.single_apply]
        simp only [eq_comm]) _ (g.comp f) (fun c => by
        obtain ⟨c, rfl⟩ := hq.1 c
        rw [RingHom.comp_apply, ← MvPolynomial.map_C q, linear_recurrence_eq_lem_228, MvPolynomial.eval₂Hom_C,
          show θ (U.j c) = MvPowerSeries.C c from RingHom.congr_fun X.1 c, MvPowerSeries.map_C]; rfl) (fun _ => rfl) P0 hP
      exact ⟨G.map f, (eval₂_map f g _).trans CoreArithmeticNs3954, fun h => G2 (by rw [← eval₂_map, ← derivative_map]; exact h)⟩

include el ex e1 e2 in
theorem matrix_linear_mem_lem_1406 : MvpolyPolyStruct196 := fun p W _ m U w d P P0 => by
  have coeffDef_22 : MatrixLinearNs1720 p (MatrixLinearNs1250 m W) := IsWittSubspaceLtPred2 w.2.1
  have all : ∀ N j n, n + j = N → ∀ V : SchemesCurvesNs794 p W m, V.AbelianHeightsNs490 → ∀ P y, CoreArithmeticNs3170 V (ArtinGaloisNs2632 N P y n) := fun N j => by
    induction j with
    | zero => rintro n rfl V d; exact ArtinGaloisStruct12 e1 e2 w d n
    | succ j ih => exact fun n e V d => matrix_linear_eq_lem_192 el ex e1 e2 w d N n (ih (n + 1) (by omega))
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 U.pad d
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 w.2.1 w.2.2.1.isPrime
  haveI : IsDomain (MatrixLinearNs1250 m W) := NoZeroDivisors.to_isDomain _
  haveI := (e1 p W m U w).1
  haveI : CharZero U.S := charZero_of_inj_zero fun n hn => by_contra fun n0 => by
    rw [← Nat.ordProj_mul_ordCompl_eq_self n p, Nat.cast_mul, Nat.cast_pow, (U.pad.1.pow _).left.mul_left_eq_zero_iff] at hn
    have := (Nat.coprime_ordCompl w.1 n0).cast (R := U.S)
    rw [hn, isCoprime_zero_right] at this
    exact ideal_prime_dvd_lem d this.dvd
  obtain ⟨h, V, π, y, a, b, c⟩ : CoreArithmeticNs3170 U fun θ u => P.eval₂ θ u = 0 := by
    refine .convex_measure_prop_of_measurable_lem d (ideal_prime_abs_eq_zero_lem P0) (fun I θ u => ∀ r ∈ I, r.eval₂ θ u = 0) ?_ fun θ u r X =>
      ⟨RingHom.ker (eval₂RingHom θ u), ⟨RingHom.ker_isPrime _, r, fun c h => witt_subspace_eq_zero_lem_8 U.pad.2 fun k => ideal_iff_lem_68.2
        (abs_dvd_lem_8 (X.IsAbsExistsPred10 e2 w d) coeffDef_22.1 k (by rw [(eval₂_C θ u).symm.trans h]; exact dvd_zero _))⟩, fun _ h => h⟩
    rintro I ⟨_, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩
    obtain ⟨G, g1, g2⟩ := core_arithmetic_exists_lem_1248 core_arithmetic_le_lem_2850 P0 core_arithmetic_le_lem_4728
    obtain ⟨c, c0, b, e⟩ := ideal_ne_zero_of_prime_lem P0 core_arithmetic_le_lem_4728 (mt Ideal.Quotient.eq_zero_iff_mem.1 g2)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq] at e
    obtain ⟨N, hN⟩ := prime_le_lem_88 U.pad c0
    refine .convex_measure_prop_of_measurable_lem d (Set.finite_singleton ()) (fun _ => ArtinGaloisNs2632 N G 0 0) (fun _ _ => all N N 0 (zero_add N) U d G 0) fun θ u r X =>
      ⟨(), rfl, r G g1, fun h => hN (abs_dvd_lem_8 (X.IsAbsExistsPred10 e2 w d) coeffDef_22.1 N ?_), by simp⟩
    have := r _ e
    rw [eval₂_sub, eval₂_C, eval₂_mul, sub_eq_zero] at this
    exact this ▸ h.mul_right _
  refine ⟨h, V, π, y, a, b, fun z _ un θ u e r => ?_⟩
  obtain rfl := e.2.1
  exact c θ u r e (MvPowerSeries.isUnit_iff_constantCoeff.2 un)

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
