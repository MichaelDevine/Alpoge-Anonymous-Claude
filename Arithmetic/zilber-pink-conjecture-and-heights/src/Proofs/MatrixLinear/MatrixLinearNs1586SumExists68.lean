import Proofs.PolynomialRings.MatrixLinearNs1586MvpolyPolySubmodule
import Proofs.ArtinGalois.MatrixLinearNs1586PolynomialRings528
import Proofs.MatrixLinear.MatrixLinearNs1586MatrixLinearIff
import Proofs.MatrixLinear.PolynomialRingsNs1004MatrixLinearNs120
import Proofs.MatrixLinear.MatrixLinearNs2118PolyEqMvpoly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.MatrixLinearNs1586
open MvPolynomial PureShimura.W PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568.A PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {e Δ : ℕ} [IsDomain (PolynomialRingsNs1660 Y 1 z)]

theorem sum_exists_lem_68 (hd : PolynomialRingsLemmasNs Y 1 z e Δ) : ∃ a : Option (Fin (e + 1)) × κ → ℂ, PolynomialRingsNs1822 Y z a := by
  classical
  obtain ⟨M, -, m⟩ := proj (τ := Fin (e + 1)) (fun i => ConvexMeasureNs736 Y 1 z (X i)) ((e + 1) * (Δ * (e + 1) ^ e)) (fun M i => by
    obtain ⟨F, linear_recurrence_eq_lem_96, f1, -, f2⟩ := count_2 hd 1 (fun o => o.elim (X i) (mvpoly_poly_le_of_submodule_lem M X)) fun o =>
      o.rec (isHomogeneous_X ℂ i) (weighted_homog_prop_of_mvpoly_poly_lem_52 1 M X (isHomogeneous_X ℂ))
    rw [mul_one, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from mvpoly_poly_deriv_exists_lem_26] at f1
    have := matrix_linear_eq_zero_of_mvpoly_poly_lem_64 (ConvexMeasureNs736 Y 1 z) (surj_iff_of_mvpoly_poly_lem.2 f2)
    simp only [artin_galois_prop_of_mvpoly_poly_lem_394] at this
    exact ⟨F, linear_recurrence_eq_lem_96, f1, this⟩) Finset.univ
  refine ⟨fun p => p.1.elim 0 fun j => M j p.2, fun T t s => gen T fun i => m T t (fun j => ?_) i (Finset.mem_univ i)⟩
  simpa [mvpoly_poly_le_of_submodule_lem, schemesCurvesDef_666, L] using s j

theorem complex_analytic_eq_lem_98 (hd : PolynomialRingsLemmasNs Y 1 z e Δ) {γ : Fin (e + 1) → PolynomialRingsNs1660 Y 1 z} (hγ : AlgebraicIndependent ℂ γ) {R : ℕ} (r1 : 16 ≤ R) (r2 : e + 1 ≤ R)
    (matrix_linear_le_lem_238 : Δ * (e + 1) ^ e ≤ R) : ∃ δ ≤ Δ * (e + 1) ^ e, ∃ D : MvPolynomial κ ℂ, D.IsHomogeneous δ ∧ ConvexMeasureNs736 Y 1 z D ≠ 0 ∧
      ∀ x, (matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z)).IsIntegralElem x → ∃ (m : ℕ) (c T : Fin m → _), (∀ a, (T a).totalDegree ≤ (ack 5)^[7] R + R ∧
        PolynomialRingsNs512 (ConvexMeasureNs736 Y 1 z) (T a) D) ∧ x = matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (∑ a, T a * c a) / matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) D := by
  obtain ⟨a, nn⟩ := sum_exists_lem_68 hd
  let _ := (aeval (schemesCurvesDef_666 Y z a) : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (e + 1)) ℂ) (PolynomialRingsNs1660 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial (Fin (e + 1)) ℂ) (PolynomialRingsNs1660 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 (mvpoly_poly_nat_deg_iff_lem _ _ hγ nn 0).1
  have : Algebra.IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) (PolynomialRingsNs1660 Y 1 z) := ⟨nn.int⟩
  have : Algebra.FiniteType ℂ (PolynomialRingsNs1660 Y 1 z) := .of_surjective (ConvexMeasureNs736 Y 1 z) surj_eq_lem_46
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin (e + 1)) ℂ) (PolynomialRingsNs1660 Y 1 z)
  have : Module.Finite (MvPolynomial (Fin (e + 1)) ℂ) (PolynomialRingsNs1660 Y 1 z) := Algebra.IsIntegral.finite
  obtain ⟨b, hb⟩ := polynomialRingsDef_528 (P := MvPolynomial (Fin (e + 1)) ℂ) (fun i => ConvexMeasureNs736 Y 1 z (X i)) fun T hT => gen (T.restrictScalars ℂ) hT
  obtain ⟨-, n, n1, H, mvpolyPolyDef_182, val_iff_lem_160⟩ := witt_subspace_eq_lem_6 hd _ hγ 1 (L (core_arithmetic_prop_of_inj_lem_8 a b)) (fun o => by rw [mvpoly_poly_deriv_exists_lem_26]; exact polynomial_rings_eq_lem_7448 _ o) nn
  have tr : ∀ H, (optionEquivLeft ℂ _ H).aeval (ConvexMeasureNs736 Y 1 z (L (core_arithmetic_prop_of_inj_lem_8 a b) none)) = ConvexMeasureNs736 Y 1 z (aeval (L (core_arithmetic_prop_of_inj_lem_8 a b)) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hb := hb (ConvexMeasureNs736 Y 1 z (L (core_arithmetic_prop_of_inj_lem_8 a b) none)) (by
    simp only [L, map_sum, algebraMap_smul, ← smul_eq_C_mul, map_smul]
    rfl) (matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (L (core_arithmetic_prop_of_inj_lem_8 a b) none)) rfl
  have val_eq_of_prime_lem_22 := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (e + 1)) ℂ) (ConvexMeasureNs736 Y 1 z (L (core_arithmetic_prop_of_inj_lem_8 a b) none))
  have ir := minpoly.irreducible val_eq_of_prime_lem_22
  have z0 := (tr H).trans ((val_iff_lem_160 H).2 dvd_rfl)
  rw [Polynomial.eq_of_monic_of_associated (minpoly.monic val_eq_of_prime_lem_22) mvpolyPolyDef_182.mon (associated_of_dvd_dvd (minpoly.isIntegrallyClosed_dvd val_eq_of_prime_lem_22 z0) (by
    obtain ⟨F, hF⟩ := (optionEquivLeft ℂ _).surjective (minpoly (MvPolynomial (Fin (e + 1)) ℂ) (ConvexMeasureNs736 Y 1 z (L (core_arithmetic_prop_of_inj_lem_8 a b) none)))
    rw [← hF]
    exact map_dvd _ ((val_iff_lem_160 F).1 (by rw [← tr, hF, minpoly.aeval]))))] at hb ir
  have t2 : ∀ H, (optionEquivLeft ℂ _ H).aeval (matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (L (core_arithmetic_prop_of_inj_lem_8 a b) none)) = matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (aeval (L (core_arithmetic_prop_of_inj_lem_8 a b)) H) := fun H =>
    (Polynomial.aeval_algebraMap_apply _ _ _).trans (congrArg _ (tr H))
  have fa : ∀ g, matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (aeval (fun j => L a (some j)) g) = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ g := fun g =>
    (congrArg (algebraMap (PolynomialRingsNs1660 Y 1 z) _) (comp_aeval_apply _ (ConvexMeasureNs736 Y 1 z) g)).trans (IsScalarTower.algebraMap_apply _ (PolynomialRingsNs1660 Y 1 z) _ g).symm
  have no := polynomial_rings_prop_of_mvpoly_poly_lem_52 (b := (ack 5)^[7] R) (matrix_linear_exists_lem (ConvexMeasureNs736 Y 1 z) (L (core_arithmetic_prop_of_inj_lem_8 a b) none)) _ r1 (by simpa using r2) (FaithfulSMul.algebraMap_injective _ _)
    mvpolyPolyDef_182.mon ir (by rw [mvpolyPolyDef_182.deg]; omega) (fun i => (mvpolyPolyDef_182.co i).totalDegree_le.trans (by omega)) ((t2 H).trans (matrix_linear_eq_lem_4728.2 ((val_iff_lem_160 H).2 dvd_rfl))) le_rfl
  rw [← deriv_eq_of_mvpoly_poly_lem_218, t2] at hb no
  refine ⟨n - 1, by omega, _, polynomial_rings_eq_of_mvpoly_poly_lem_730 (core_arithmetic_prop_of_inj_lem_8 a b) (IsHomogeneous.pderiv (i := none) (φ := H) (by
    simpa only [mvpoly_poly_deriv_exists_lem_26, mul_one, IsHomogeneous] using mvpolyPolyDef_182.hom)), fun e0 => ?_, fun x ⟨p, p1, p2⟩ => ?_⟩
  · have h1 := map_dvd (optionEquivLeft ℂ _) ((val_iff_lem_160 _).1 e0)
    have h2 := (mvpolyPolyDef_182.deg ▸ mvpolyPolyDef_182.pos).ne'
    rw [deriv_eq_of_mvpoly_poly_lem_218] at h1
    exact h2 (Polynomial.derivative_eq_zero.1 (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  have hx : IsIntegral (MvPolynomial (Fin (e + 1)) ℂ) x := isIntegral_trans (A := PolynomialRingsNs1660 Y 1 z) x
    ⟨p.map (ConvexMeasureNs736 Y 1 z).toRingHom, p1.map _, (Polynomial.eval₂_map _ _ _).trans p2⟩
  obtain ⟨g, rfl⟩ := hb x hx
  obtain ⟨m, c, w, rfl⟩ := Submodule.mem_span_set'.1 (no g hx)
  refine ⟨m, fun t => aeval (fun j => L a (some j)) (c t), fun t => ∑ i, aeval (fun j => L a (some j)) ((w t).1 i) *
    L (core_arithmetic_prop_of_inj_lem_8 a b) none ^ (i : ℕ), fun t => ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (add_le_add
      ((artin_galois_eq_lem_7166 (fun j => polynomial_rings_eq_lem_7448 a _) _).trans ((w t).2.2 i)) (((polynomial_rings_eq_lem_7448 _ _).pow _).totalDegree_le.trans ?_)), ?_⟩, congrArg (· / _) ?_⟩
  · have := i.2.trans_eq mvpolyPolyDef_182.deg
    omega
  · obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (w t).2.1
    refine ⟨q.map (aeval fun j => L a (some j)).toRingHom, witt_subspace_eq_lem_336.map _, ?_⟩
    rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) _ from RingHom.ext fa]
    simpa only [map_sum, map_mul, map_pow, fa, Algebra.smul_def] using core_arithmetic_exists_lem_182
  · simp only [map_sum, map_mul, map_pow, fa, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul]; ring

theorem matrix_linear_eq_lem_13368 : IsMatrixLinearIffPred134 fun e Δ => (ack 5)^[8] (Δ * (e + 1) ^ e + e + 16) := by
  intro e Δ A κ _ Y z complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hd ⟨M, ind⟩
  have : IsDomain (PolynomialRingsNs1660 Y 1 z) := mvpoly_poly_iff_lem_90 complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨δ, h_step_hyp_59176, D, d, d0, h⟩ := complex_analytic_eq_lem_98 (Y := Y) (z := z) (R := Δ * (e + 1) ^ e + e + 16) hd ((ideal_iff_of_mvpoly_poly_lem_4 (g := L fun p => M p.1 p.2) (polynomial_rings_eq_lem_7448 _)).2 (by
    simp only [mvpoly_poly_eq_lem_1494]; exact ind)) (by omega) (by omega) (by omega)
  have zc : ∀ y ∈ Y, ∀ l : ℂ, l • z y ∈ MatrixLinearNs332 Y 1 z := fun y m l P hP => hP _ ⟨y, m, l, by simp [funext_iff]⟩
  refine ⟨δ, D, h_step_hyp_59176, d, by simpa using mt (mvpoly_poly_weighted_homog_iff_lem_2 d).2 d0, fun k f i P Q ⟨H, h1, h2, h3⟩ hP hQ ⟨y₀, m₀, q₀⟩ hf => ?_⟩
  have q0 : ConvexMeasureNs736 Y 1 z Q ≠ 0 := fun c => q₀ ((mvpoly_poly_weighted_homog_iff_lem_2 hQ).1 c y₀ m₀)
  obtain ⟨m, j, c, T, t1, t2⟩ := mvpoly_poly_exists_of_tot_deg_lem (fun P => polynomial_rings_iff_of_mvpoly_poly_lem_54) matrix_eq_lem_2082 d d0 h hP hQ q0 ((mvpoly_poly_iff_lem_176 q0).2 ⟨H, h1, cont_iff_lem.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * z y o) = l • z y by simp [funext_iff], ← Polynomial.eval₂_at_apply,
      show eval (l • z y) P = eval (l • z y) Q * (l ^ k * f y) by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 hP, polynomial_rings_eq_of_mvpoly_poly_lem_856 hQ, ← hf y hy]; ring]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ ((PolynomialRingsNs2178.nat_deg_eq_of_mvpoly_poly_lem_12 (RingHom.id ℂ) (fun m => (h2 m).1) l (f y) (z y)).trans
      (mul_eq_zero_of_right _ (h3 y hy))))⟩)
  refine ⟨m, j, c, T, fun a => ?_, fun y hy q => mul_right_cancel₀ q ?_⟩
  · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := t1 a
    obtain ⟨G, g1, g2⟩ := (mvpoly_poly_iff_lem_176 d0).1 polynomial_rings_le_lem_1056
    refine ⟨a1.trans ?_, a2, a3, polynomial_rings_le_lem_1128, PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.hint g1 fun y hy l convexMeasureDef_642 => ?_⟩
    · have : _ ≤ _ := Function.id_le_iterate_of_id_le (f := ack 5) (fun n => (lt_ack_right 5 n).le) 7 (Δ * (e + 1) ^ e + e + 16)
      exact ((Nat.add_le_add_left this _).trans ((two_mul _).ge.trans (Nat.le_add_right _ 3))).trans
        ((abelian_heights_le_lem_112 2 _).2.trans (Function.iterate_succ_apply' _ 7 _).ge)
    · have := (abs_sum_ne_zero_lem (eval (l • z y)) G (T a) D (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 d]; exact mul_ne_zero (pow_ne_zero _ convexMeasureDef_642) hy.2)).1
        (polynomial_rings_iff_of_mvpoly_poly_lem_54.1 g2 _ (zc y hy.1 l))
      rwa [polynomial_rings_eq_of_mvpoly_poly_lem_856 d, polynomial_rings_eq_of_mvpoly_poly_lem_856 polynomial_rings_le_lem_1128, pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ convexMeasureDef_642), mul_div_assoc] at this
  · have := polynomial_rings_iff_of_mvpoly_poly_lem_54.1 t2 _ (zc y hy 1)
    simp only [one_smul, map_sub, map_mul, map_sum, ← hf y hy] at this
    linear_combination this

end PureShimuraBounds.K.MatrixLinearNs1586
