import Proofs.PolynomialRings.RAbsEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.R
open ArtinGaloisNs1838.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem deriv_sum_eq_of_mvpoly_poly_lem_62 (h : MatrixLinearNs2828 t) (i : MatrixLinearNs62 p ι) (hd : LinearRecurrenceNs14 d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : MatrixLinearNs380 θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (deriv_sum_eq_of_coeff_lem n R t h).1
  refine sub_eq_zero.1 (matrix_det_eq_lem_252 i.1 b pm D (fun z => (log_card_sum_le_lem h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm, mul_assoc]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem artin_galois_eq_zero_lem_544 (c : CoreArithmeticNs782 p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (tensor_liouville_prop_lem_2 c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [tensorLiouvilleDef_20 (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem submoduleDef_248 {V : ValuationSubring ℂ} (hp : p.Prime) (core_arithmetic_eq_lem_15176 : V.valuation p < 1) (v : CoreArithmeticNs782 p V) (g : PolynomialRingsNs712 p t) (c : MatrixLinearNs1610 p S) (i : MatrixLinearNs62 p ι)
    (hd : LinearRecurrenceNs14 d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := bij_eq_lem_46 i
  have := polynomial_rings_eq_lem_902 (V := V)
  have := core_arithmetic_exists_lem_1258 hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := mvpoly_poly_exists_of_ideal_prime_lem (mvpoly_poly_iff_lem_144.1 (show SchemesCurvesNs856 p (ev (ι ∘ t)) from computable_eq_lem_1182 ι t ▸ (schemes_curves_eq_lem_1776 h).comp i.measurableDef_2)) (mt core_arithmetic_exists_lem_28.1 z)
  obtain ⟨a, ha⟩ := computable_abs_exists_lem (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (core_arithmetic_ne_zero_lem_632 core_arithmetic_eq_lem_15176 ▸ val_iff_lem_160 _ (core_arithmetic_exists_lem_28.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := ideal_iff_lem_8.1 ((mvpoly_poly_eq_lem_1102 f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : CoreArithmeticNs782 p (PowerSeries V) := polynomial_rings_eventually_of_mvpoly_poly_lem_14 (.refl _) v
  obtain ⟨θ, t1, t2⟩ := schemes_curves_eq_lem_3644 h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (mvpoly_poly_eq_lem_580 (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := extend_2 c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((deriv_sum_eq_of_mvpoly_poly_lem_62 h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (schemes_curves_eq_lem_3492 i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, core_arithmetic_ne_zero_lem_632 core_arithmetic_eq_lem_15176, map_zero, zero_mul, ← ev, ← computable_eq_lem_1182, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (mvpoly_poly_eq_lem_580 (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem convex_measure_prop_lem_346 : IsIdealExistsPred4 := fun p V n R _ t hp core_arithmetic_eq_lem_15176 v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 c
  have := g.2.2
  have := bij_eq_lem_46 i
  refine ⟨fun ζ => ?_, fun x x' e r l => (polynomial_rings_exists_lem_296 hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => artin_galois_eq_zero_lem_544 c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (polynomial_rings_eq_lem_782 b (k x) (k x') ((mk (I p A)).comp j) (tensorLiouvilleDef_20 pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := polynomial_rings_eq_lem_3212 hp core_arithmetic_eq_lem_15176 g (r := 1) (mt core_arithmetic_exists_lem_28.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := extend_2 c.1 i v pm x
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_eq_lem_7804 hp (computable_eq_lem_1182 ι t ▸ (schemes_curves_eq_lem_1776 g.1).comp i.measurableDef_2) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (coeff_le_lem_2 l).isPrimitive, submoduleDef_248 hp core_arithmetic_eq_lem_15176 v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [core_arithmetic_ne_zero_lem_632 core_arithmetic_eq_lem_15176, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => artin_galois_eq_zero_lem_544 c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := linear_recurrence_eq_lem_500 _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (tensorLiouvilleDef_20 pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (tensorLiouvilleDef_20 (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := matrixLinearDef_496 g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (mvpoly_poly_eq_lem_580 (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := extend_2 c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (schemes_curves_eq_lem_3492 i.1 (IsHausdorff.bot _) (tensorLiouvilleDef_20 pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, linear_recurrence_eq_lem_486 A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => polynomial_rings_eq_lem_6020 a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (polynomial_rings_eq_lem_6020 c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end PureShimura.PolynomialRingsNs526.R
