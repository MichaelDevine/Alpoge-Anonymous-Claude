import Proofs.SchemesCurves.SchemesCurvesNs588PolynomialRingsNs1660
import Proofs.SchemesCurves.SchemesCurvesNs588SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs744SurjSurjStruct
import Proofs.MatrixLinear.TThreeSiteGhz

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : CoreArithmeticNs1920 n A}

theorem PolynomialRingsNs1660.measurableDef_2 (r : PolynomialRingsNs1660 p t) : SchemesCurvesNs856 p t := fun B _ I c polynomial_rings_eq_lem_4420 x τ s =>
  by simpa only [RingHom.ext_iff, RingHom.comp_apply, Ideal.Quotient.eq] using
    SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p m R t r.1 r.2.2 B I c polynomial_rings_eq_lem_4420 ((Ideal.Quotient.mk I).comp x) τ fun i => Ideal.Quotient.eq.2 (s i)
theorem PolynomialRingsNs1660.prime_eventually_lem (r : PolynomialRingsNs1660 p t) : Prime (p : R) :=
  have := r.2.1
  have := (Ideal.Quotient.mk (Ideal.span {(p : R)})).domain_nontrivial
  (Ideal.span_singleton_prime r.1.1.ne_zero).1 ((Ideal.Quotient.isDomain_iff_prime _).1 r.2.1)
theorem PolynomialRingsNs1660.ideal_eq_of_prime_lem (r : PolynomialRingsNs1660 p t) (hp : p.Prime) : CharP (R ⧸ Ideal.span {(p : R)}) p :=
  have := r.2.1
  (CharP.charP_iff_prime_eq_zero hp).2 ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 dvd_rfl)
theorem PolynomialRingsNs2010.matrix_linear_ne_zero_of_matrix_lem_2 (P : Prime (p : R)) (c : PolynomialRingsNs2010 p η h) : ¬ (p : R) ∣ h := fun d => P.not_dvd_one (c.2.2.1 1
  ((map_natCast η p ▸ map_dvd η d).trans c.2.1.dvd))
theorem schemes_curves_eq_lem_2856 : IsIdealPrimeInjExistsPred2 := fun p m R _ t hp r => by
  have := Fact.mk hp
  have := r.ideal_eq_of_prime_lem hp
  obtain ⟨pa, _, f, matrix_det_deriv_eq_lem_18, scheme_eq_lem_284⟩ := id r
  obtain ⟨_, _, -⟩ := mvpoly_poly_ideal_ne_zero_lem_14 matrix_det_deriv_eq_lem_18 scheme_eq_lem_284
  have := pa.2
  obtain ⟨φ, ⟨e, -⟩, -⟩ := SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p m R t pa r.2.2 R _ this (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => t i ^ p) fun i => rfl
  refine ⟨r.prime_eventually_lem, (schemes_curves_prop_of_ideal_prime_lem_2 r.prime_eventually_lem pa.1).1, (schemes_curves_prop_of_ideal_prime_lem_2 r.prime_eventually_lem pa.1).2, r.measurableDef_2, ⟨φ, fun f => Ideal.Quotient.eq.1
    (DFunLike.congr_fun e f)⟩, fun S _ η h c => ?_⟩
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ideal_inj_prop_lem c.2.1 c.2.2.1 c.2.2.2
  let _ := (Ideal.quotientMap _ η (ideal_inj_exists_lem (p := p) η)).toAlgebra
  have r' : PolynomialRingsNs1660 p (η ∘ t) := ⟨c.1, IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (c.matrix_linear_ne_zero_of_matrix_lem_2 r.prime_eventually_lem))), _, RingHom.Etale.stableUnderComposition _ _ matrix_det_deriv_eq_lem_18
      (Algebra.Etale.of_isLocalizationAway (Ideal.Quotient.mk _ h)), fun i => congrArg (Ideal.quotientMap _ η (ideal_inj_exists_lem η)) (scheme_eq_lem_284 i)⟩
  refine ⟨r', (injective_iff_map_eq_zero _).2 fun z e => (schemes_curves_exists_of_ideal_lem_36 (π := (p : R))).1 z fun k =>
    abs_dvd_lem c.1.1 c.2.2.1 k z (e ▸ dvd_zero _), fun A _ I x _ polynomial_rings_eq_lem_4420 u => existsUnique_of_exists_of_unique ?_ fun y y' a b => ?_⟩
  · have u' : IsUnit (Ideal.quotientMap (I := .span {(p : R)}) I x ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
      (Ideal.Quotient.mk _ h)) := u.map (Ideal.Quotient.mk I)
    have k := fun z => IsLocalization.Away.lift_eq (S := S ⧸ Ideal.span {(p : S)}) _ u' (Ideal.Quotient.mk _ z)
    obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, -⟩ := SchemesCurvesNs744.mvpoly_poly_tot_deg_exists_lem_44 p m S _ c.1 r'.2.2 A I ‹_› polynomial_rings_eq_lem_4420 ((IsLocalization.Away.lift _ u').comp
      (Ideal.Quotient.mk (.span {(p : S)}))) (fun i => x (t i)) fun i => (k _).symm
    exact ⟨y, r.measurableDef_2.ext polynomial_rings_eq_lem_4420 (fun z => Ideal.Quotient.eq.1 ((DFunLike.congr_fun core_arithmetic_le_lem_1694 _).trans (k z))) y2⟩
  · have a : ∀ z, y (η z) = x z := DFunLike.congr_fun a
    have b : ∀ z, y' (η z) = x z := DFunLike.congr_fun b
    refine r'.measurableDef_2.ext polynomial_rings_eq_lem_4420 (fun s => ?_) fun i => (a _).trans (b _).symm
    obtain ⟨k, z, w, e⟩ := c.2.2.2 s
    have e1 := congrArg y e
    have e2 := congrArg y' e
    simp only [map_sub, map_mul, map_pow, map_natCast, a, b] at e1 e2
    rw [← I.unit_mul_mem_iff_mem (u.pow k), show x h ^ k * (y s - y' s) = p * (y w - y' w) by linear_combination e1 - e2]
    exact I.mul_mem_right _ polynomial_rings_eq_lem_4420
theorem artin_galois_eq_lem_24 (hp : p.Prime) {t' : Fin m → S} (r : PolynomialRingsNs1660 p t') (e : SchemesCurvesNs856 p t) (e' : SchemesCurvesNs856 p (η ∘ t)) {φ : R →+* R} (c : Lift p φ) :
    ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ := by
  obtain ⟨ψ, k⟩ := (schemes_curves_eq_lem_2856 p m S t' hp r).2.2.2.2.1
  have := r.1.2
  obtain ⟨φ', ⟨a, b⟩, -⟩ := e' S _ this (Ideal.mem_span_singleton_self _) ψ (fun i => η (φ (t i))) fun i => by
    simpa using neg_mem (ideal_le_lem_62 (x := η) k c (t i))
  have k' : Lift p φ' := fun f => by simpa using add_mem (a f) (k f)
  exact ⟨φ', k', e.ext (Ideal.mem_span_singleton_self _) (ideal_le_lem_62 k' c) b⟩
theorem schemes_curves_eq_lem_250 (d : MatrixLinearRingNs4 A) (a : CoreArithmeticNs3732 H μ M) : CoreArithmeticNs3732 H μ (M.map d) := fun i j c => (congrArg d (a i j c)).trans (map_zero d)
theorem schemes_curves_eq_lem_3020 : IsIdealDetExistsPred2 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' artinGaloisDef_260 artin_galois_mem_lem_526 fl => by
  have := o'.pad.2
  have := Fact.mk hp
  have G := (g.2 p μ hp l w).2 S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have J : IsUnit (of fun i j => b.d i (η (a.t j))).det := by
    refine isUnit_of_mul_isUnit_left (y := (of fun i j => (k⁻¹ *ᵥ fun c => η (a.A i c)) (e j).1).det) ?_
    rw [← det_mul]
    convert he using 2
    ext i j
    have q : ∀ v, (MatrixLinearNs16 H μ S *ᵥ ad H.L S v *ᵥ G.h) (e j).1 = v (e j).1 := fun v => by
      rw [L.matrix_eq_lem_1910 _ G.h, G.linear_recurrence_eq_lem_392]; simp [MatrixLinearNs16, PolynomialRingsNs1498, mulVec_diagonal, (e j).2.1]
    have := congrArg (fun M => (MatrixLinearNs16 H μ S *ᵥ (k⁻¹ * M) *ᵥ G.h) (e j).1) (fl i)
    simp only [mul_add, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 artinGaloisDef_260), ← mul_assoc k⁻¹ _ k, (linear_recurrence_eq_lem_872 artinGaloisDef_260).1.2,
      nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 artinGaloisDef_260), add_mulVec, mulVec_add, G.matrix_linear_eq_zero_lem_1332 (matrix_linear_le_lem_816 (det_eq_lem artin_galois_mem_lem_526 (det_eq_of_matrix_lem_126 artinGaloisDef_260)) (schemes_curves_eq_lem_250 _ artin_galois_mem_lem_526)),
      zero_add, q] at this
    simpa [o'.dt, mulVec_sum, mulVec_smul, mul_apply, ite_apply] using this.symm
  have e' : SchemesCurvesNs856 p (η ∘ a.t) := o'.measurableDef_2.polynomial_rings_prop_of_matrix_det_lem_6 o'.dt J
  obtain ⟨-, _, f, matrix_det_deriv_eq_lem_18, scheme_eq_lem_284⟩ := id r
  obtain ⟨-, _, f', h_step_hyp_12876, ft'⟩ := id r'
  have := r'.ideal_eq_of_prime_lem hp
  refine ⟨J, fun z d => by_contra fun c => ?_, fun φ => artin_galois_eq_lem_24 hp r' o.measurableDef_2 e', fun V _ _ x x' _ u v =>
    (mvpoly_poly_ideal_ne_zero_lem_14 h_step_hyp_12876 ft').2.2.1.elim fun _ y => e'.core_arithmetic_eq_lem_236 y u fun i => DFunLike.congr_fun v _⟩
  obtain ⟨Q, q, y⟩ := (mvpoly_poly_ideal_ne_zero_lem_14 matrix_det_deriv_eq_lem_18 scheme_eq_lem_284).2.2.2 z c
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 y
  refine e'.mvpoly_poly_val_le_lem (Ideal.Quotient.mk (.span {(p : S)})) q ?_
  rw [show MvPolynomial.aeval (η ∘ a.t) Q = η (MvPolynomial.aeval a.t Q) from
    ((MvPolynomial.map_aeval _ η Q).trans (MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl)).symm, ← y, map_add, map_mul, map_mul, map_natCast]
  exact dvd_add (d.mul_left _) (dvd_mul_left _ _)⟩

theorem det_eq_zero_lem_20 (τ : A →+* S) : τ (CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M) = CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ (M.map τ) := τ.map_det _
theorem has_sum_eq_lem_32 (c : ∀ i j k, H.wt i ⬝ᵥ μ = 1 → H.wt j ⬝ᵥ μ = 1 → H.wt k ⬝ᵥ μ ≠ 1 → M i k * N k j = 0) :
    CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ (M * N) = CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M * CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ N := (congrArg det (Matrix.ext fun i j => by
  rw [submatrix_apply, mul_apply, ← Fintype.sum_subtype_add_sum_subtype (H.wt · ⬝ᵥ μ = 1),
    Finset.sum_eq_zero (s := .univ) fun (k : {k // ¬ H.wt k ⬝ᵥ μ = 1}) _ => c _ _ _ i.2 j.2 k.2, add_zero]; rfl)).trans (det_mul _ _)
theorem schemes_curves_eq_of_abs_lem_10 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (f : CoreArithmeticNs3732 H μ N) : CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ (M * N) = CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M * CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ N :=
  has_sum_eq_lem_32 fun _ j k _ a b => mul_eq_zero_of_right _ (f k j (by have := abs_le.1 (w k); omega))
theorem schemes_curves_eq_of_abs_lem_4 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (a : IsArtinGaloisNeZeroPred6 H Λ M) (f : CoreArithmeticNs3732 H μ M) : IsUnit (CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M) :=
  isUnit_of_mul_isUnit_right (x := CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M⁻¹) (by
    rw [← schemes_curves_eq_of_abs_lem_10 w f, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), CoreArithmeticNs1734.artin_galois_exists_of_poly_lem, submatrix_one _ Subtype.val_injective, det_one]; exact isUnit_one)
theorem schemes_curves_eq_zero_of_ideal_lem_8 {a : CoreArithmeticNs812 n m R} {I : Ideal A} {x : R →+* A} : SchemesCurvesNs588 H a I x x 1 := by
  refine ⟨fun _ => by simp, fun J => if J = 0 then 1 else 0, fun J => ?_, fun j => (eventually_gt_atTop 0).mono fun N z r c => ?_⟩
  · by_cases c : J = 0
    · simp [c]
    · simp only [if_neg c, sub_self, smul_zero]; exact (CombinatoricsGraphNs812.core_arithmetic_eq_zero_lem_856 c).symm
  · rw [Finset.sum_eq_single_of_mem 0 (by simpa using fun _ => z) fun J _ c => by simp only [if_neg c, zero_smul],
      show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] from
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl]
    simp [CoreArithmeticNs1734.mvpoly_poly_ideal_eq_zero_lem_10]
theorem matrix_linear_eq_of_ideal_lem : IsAbelianHeightsEqPred958 := fun _ _ H s => (IsMatrixLinearPropPred s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ => by
  have o := matrix_linear_eq_lem_3778 ok
  have p2 : p ≠ 2 := by have := (g.2 p μ hp l w).1; omega
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ok.wn
  refine ⟨?_, fun φ x e => ⟨1, e ▸ schemes_curves_eq_zero_of_ideal_lem_8, (one_mul _).symm⟩, ?_, fun f => ?_, fun u => ?_⟩
  · rintro m' b η k _ IsNormAbsLtPred fl ⟨Y₀, t₀, rfl⟩ cm B _ ψ x _ _ pa mvpoly_poly_le_of_submodule_lem ⟨Y₁, t₁, rfl⟩ ⟨Y₂, t₂, rfl⟩
    have h := core_arithmetic_eq_of_prime_lem_26 hp p2 pa
    obtain ⟨Y₃, t₃, -⟩ := o.core_arithmetic_exists_lem_932 hp h (x := (x.comp b.φ).comp η) (x' := (ψ.comp x).comp η) fun f => t₁.1 (η f)
    have z := core_arithmetic_prop_of_ideal_lem_10 x (matrix_linear_le_lem x) t₀
    rw [ConvexMeasureCellNs6, (o.core_arithmetic_exists_lem_932 hp h t₂.1).unique t₂ (o.core_arithmetic_eq_lem_24610 hp h z.1 z t₃.1 t₃), show a.G.map (x.comp η) = (a.G.map η).map x from rfl,
      mul_assoc Y₃, mul_assoc Y₃, ← Matrix.map_mul, ← Matrix.map_mul, cm, Matrix.map_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) ((matrix_linear_eq_lem_3778 IsNormAbsLtPred).core_arithmetic_eq_lem_21182 hp h t₁.1 t₁ o fl t₃)
  · rintro φ x _ _ f pa mvpoly_poly_le_of_submodule_lem ⟨Y, y, rfl⟩ ⟨k', -, rfl⟩ artinGaloisDef_260 artin_galois_mem_lem_526 cm
    have a' := polynomial_rings_prop_lem_392 artinGaloisDef_260 φ
    refine ⟨⟨fun z => by
      simpa only [cm.trans rfl, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 a')] using matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 artin_galois_mem_lem_526 φ) (det_eq_of_matrix_lem_126 a')) (matrix_linear_le_lem_816 z artin_galois_mem_lem_526),
      fun z => linear_recurrence_eq_of_det_lem_2 artin_galois_mem_lem_526 (det_eq_of_matrix_lem_126 artinGaloisDef_260).isRegular (cm.symm ▸ matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 artin_galois_mem_lem_526 φ) z)⟩, ?_⟩
    obtain ⟨u, hu⟩ := schemes_curves_eq_of_abs_lem_4 w a' (IsCoreArithmeticEqPred1214 artin_galois_mem_lem_526 φ)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := schemes_curves_eq_of_abs_lem_4 w artinGaloisDef_260 artin_galois_mem_lem_526
    refine ⟨u⁻¹ * v, u.isUnit.dvd_mul_left.1 ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 ?_)⟩
    have := congrArg (fun M => Ideal.Quotient.mk (.span {(p : A)}) (CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ M)) cm
    beta_reduce at this
    rw [schemes_curves_eq_of_abs_lem_10 w artin_galois_mem_lem_526, map_mul, det_eq_zero_lem_20, det_eq_zero_lem_20 (M := _ * _), Matrix.map_mul, 
      show Y.map (Ideal.Quotient.mk (.span {(p : A)})) = (1 : CoreArithmeticNs1920 _ A).map (Ideal.Quotient.mk _) from
      Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((o.core_arithmetic_dvd_lem_104 hp (core_arithmetic_eq_of_prime_lem_26 hp p2 pa) y.1 y).2 i j)),
      ← Matrix.map_mul, one_mul, Matrix.map_mul, has_sum_eq_lem_32 (N := (coeffDef_30 p H μ A * k').map (Ideal.Quotient.mk (.span {(p : A)}))) fun i j r _ _ z => mul_eq_zero_of_right _
        ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (by
          rw [coeffDef_30, diagonal_mul]; exact (dvd_pow_self _ (by have := abs_le.1 (w r); omega)).mul_right _))] at this
    simp only [← det_eq_zero_lem_20] at this hu
    rw [← hu, ← core_arithmetic_eq_lem_15176] at this
    rw [mul_sub, Units.val_mul, mul_assoc, u.mul_inv_cancel_left, map_sub, map_mul, map_mul, ← this, mul_comm, sub_self]
  · rw [linear_recurrence_eq_lem_500, show CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ (coeffDef_30 p H μ R * k) = CoreArithmeticNs1734.artin_galois_exists_of_poly_lem H μ k from congrArg det (Matrix.ext fun i j => by simp [coeffDef_30, i.2])]
    exact schemes_curves_eq_of_abs_lem_4 w linear_recurrence_eq_lem_486 fun i j c => (o.pad.1.pow _).1 ((diagonal_mul _ k i j).symm.trans
      ((congrFun₂ linear_recurrence_eq_lem_500 i j).symm.trans ((f i j c).trans (mul_zero _).symm)))
  have G := (g.2 p μ hp l w).2 R _ o.pad.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨Z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, -⟩ := G.matrix_linear_mem_of_mvpoly_poly_lem_134 (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_486) (G.matrix_linear_eq_of_det_lem_24 linear_recurrence_eq_lem_486 (by rwa [linear_recurrence_eq_lem_500, matrix_det_eq_lem_372] at u))
  have y : a.G * (k⁻¹ * ex H Z) = ex H ((p : R) • Z) * coeffDef_30 p H μ R := by
    rw [linear_recurrence_eq_lem_500, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486), G.matrix_linear_eq_lem_830 matrix_linear_mem_lem_1776]
  have d : CoreArithmeticNs3732 H μ (coeffDef_30 p H μ R) := fun i j c => diagonal_apply_ne _ (ne_of_apply_ne (H.wt · ⬝ᵥ μ) c.ne)
  have q : ∀ Y, CoreArithmeticNs3732 H μ (Y * ex H ((p : R) • Z)) ↔ CoreArithmeticNs3732 H μ (Y * a.G) := fun Y =>
    ⟨fun z => linear_recurrence_eq_of_det_lem_2 matrix_linear_ne_zero_lem_38 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_486) (G.linear_recurrence_eq_lem_116 matrix_linear_mem_lem_1776))).isRegular (by rw [mul_assoc, y, ← mul_assoc]; exact matrix_linear_le_lem_816 z d),
      fun z => linear_recurrence_eq_of_det_lem_2 d (by rw [coeffDef_30, det_diagonal, Finset.prod_pow_eq_pow_sum]; exact o.pad.1.pow _)
        (by rw [mul_assoc, ← y, ← mul_assoc]; exact matrix_linear_le_lem_816 z matrix_linear_ne_zero_lem_38)⟩
  obtain ⟨e, he⟩ := ok.sumDef_80
  exact (existsUnique_congr fun φ => ⟨fun ⟨b, Y, c, d⟩ => ⟨fun f => by simpa using add_mem (b f) (ok.pad.2 f), _, ⟨Y, c, rfl⟩,
    (q Y).1 d⟩, fun ⟨_, _, ⟨Y, c, e⟩, d⟩ => ⟨c.1, Y, c, (q Y).2 (e ▸ d :)⟩⟩).1 (o.matrix_linear_prop_lem_1354 hp (core_arithmetic_eq_of_prime_lem_26 hp p2 o.pad) G e he a.φ Z matrix_linear_mem_lem_1776)⟩

end PureShimura.SchemesCurvesNs588
