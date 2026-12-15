import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs1452ExplicitInequalities
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticExists
import Proofs.CoreArithmetic.SchemesCurvesNs588CoeffSum2
import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.CoreArithmetic.MatrixLinearNs1010ConvexMeasure4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Lie (MatrixLinearNs34)
variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : CoreArithmeticNs1920 n A} {x y Z Z' : IsPolynomialRingsEqPred490 n A} {S T U : Set (Fin l → ℤ)}
def _root_.PureShimuraBounds.M.IsZetaLseriesLtPred2 {P : ∀ {n l : ℕ}, ArtinGaloisNs1828 n l → ℕ → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (k : ℕ) (X : Prop) (_ : X = MatrixLinearNs1452.CoreArithmeticNs186 P) : Prop :=
  ∀ n l (H : ArtinGaloisNs1828 n l), MatrixLinearNs1452.Std H → ∃ c ≤ k * ((matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ Λ, P H c Λ
theorem ideal_det_prime_exists_lem (s : MatrixLinearNs1452.Std H) : ∃ c ≤ 1 * ((matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 6), 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p →
    (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧ ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → ArtinGaloisNs636 H μ A := by
  refine ⟨(matrix_linear_mem_lem_2370 H.L ℤ).det.natAbs + 6, by omega, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (matrix_linear_mem_lem_2370 H.L A).det = (matrix_linear_mem_lem_2370 H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (ideal_matrix_prime_exists_lem _))).symm
  exact ⟨d A ▸ u _ (fun z => s.matrix_linear_mem_lem_2370 (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' m'' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : CoreArithmeticNs1920 n A} {u : Fin m → A}
theorem polynomial_rings_eq_lem_4886 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 IsPolynomialRingsEqPred130 rfl := fun _ _ H s => (ideal_det_prime_exists_lem s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h finrankDef_12 => by
  have o := matrix_linear_eq_lem_3778 ok
  refine ⟨o.core_arithmetic_exists_lem_932 hp h finrankDef_12, fun Y t => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h finrankDef_12 t
  have := h.2.2.1
  exact ⟨mvpoly_poly_eq_lem_1986, fun i j => Ideal.mem_span_singleton.2 (polynomial_rings_eq_lem_4406 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low (e ▸ polynomial_rings_eq_lem_4406)), fun _ _ => o.core_arithmetic_eq_lem_24610 hp h finrankDef_12 t⟩⟩
theorem polynomial_rings_eq_lem_556 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 IsMatrixExistsPred180 rfl := fun _ _ _ _ => ⟨1, by omega, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_eq_hyp_5822 fl _ _ _ _ _ _ h finrankDef_12 t =>
  (matrix_linear_eq_lem_3778 ok).core_arithmetic_eq_lem_21182 hp h finrankDef_12 t (matrix_linear_eq_lem_3778 h_eq_hyp_5822) fl⟩
theorem polynomial_rings_eq_lem_906 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 IsFinrankExistsPred178 rfl := fun _ _ H s => (ideal_det_prime_exists_lem s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa mvpoly_poly_le_of_submodule_lem => by
  have o := matrix_linear_eq_lem_3778 ok
  have h := core_arithmetic_eq_of_prime_lem_26 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have finrankDef_12 := fun x : R →+* A => ideal_le_lem_62 (x := x) mvpoly_poly_le_of_submodule_lem ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.core_arithmetic_exists_lem_932 hp h (finrankDef_12 x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := o.core_arithmetic_dvd_lem_104 hp h (finrankDef_12 x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).matrix_linear_exists_lem_1506 h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) mvpoly_poly_eq_lem_1986 (low polynomial_rings_eq_lem_4406)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ok.wn
  refine ⟨⟨_, linear_recurrence_eq_lem_954 c1 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_486 x), by rw [linear_recurrence_eq_lem_500, Matrix.map_mul, linear_recurrence_eq_lem_474, ← mul_assoc, c2, mul_assoc]⟩, fun d => combinatorics_graph_eq_lem_798
    (o.matrix_linear_eq_of_matrix_lem_1364 h.2.2.2.1 (core_arithmetic_eq_lem_6920 ok) d) (o.core_arithmetic_eq_lem_15564 hp h (finrankDef_12 x) t (d.map_natCast p) (ideal_lt_lem_10 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have log_sum_prod_exists_lem : TensorLiouvilleNs16 _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.core_arithmetic_exists_lem_932 hp h log_sum_prod_exists_lem
  have z' := core_arithmetic_prop_of_ideal_lem_10 φ (matrix_linear_le_lem φ) z
  have t₃ := o.core_arithmetic_eq_lem_24610 hp h log_sum_prod_exists_lem t₂ (finrankDef_12 x') t₁
  rw [ConvexMeasureCellNs6, mul_assoc, ← o.core_arithmetic_eq_lem_21182 hp h z.1 z o (core_arithmetic_eq_lem_6920 ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.core_arithmetic_exists_lem_932 hp h t₃.1).unique t₃ (o.core_arithmetic_eq_lem_24610 hp h (finrankDef_12 x) t z'.1 z')]⟩
theorem polynomial_rings_eq_lem_2228 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 CoreArithmeticNs1694 rfl := fun _ _ H s => (ideal_det_prime_exists_lem s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.sumDef_80.elim fun e he => (matrix_linear_eq_lem_3778 ok).matrix_linear_prop_lem_1354 hp h G e he x, fun _ => G.matrix_linear_exists_of_ideal_lem_2 h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end PureShimura.SchemesCurvesNs588
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {t : Fin m → R} {η : R →+* S} {h : R} {M N : CoreArithmeticNs1920 n A}
theorem polynomial_rings_eq_lem_3680 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 IsIdealDetExistsPred2 rfl := fun _ _ H s => (ideal_det_prime_exists_lem s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R S _ _ a b η o _ r k o' ⟨e, he⟩ r' artinGaloisDef_260 artin_galois_mem_lem_526 fl => by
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
theorem polynomial_rings_eq_lem_7284 : PureShimuraBounds.M.IsZetaLseriesLtPred2 1 IsAbelianHeightsEqPred958 rfl := fun _ _ H s => (ideal_det_prime_exists_lem s).imp fun c ⟨b₀, g⟩ => ⟨b₀, g.1, fun Λ p μ hp l w m R _ a ok A _ => by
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
namespace PureShimura.SchemesCurvesNs588
open Matrix Filter PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}
theorem polynomial_rings_eq_lem_4610 : PureShimuraBounds.M.IsZetaLseriesLtPred2 2 IsMatrixExistsPred210 rfl := fun _ _ H s => by
  obtain ⟨c, _, c0, g⟩ := ideal_det_prime_exists_lem s
  obtain ⟨c', _, -, g'⟩ := polynomial_rings_eq_lem_906 _ _ H s
  refine ⟨c + c', by omega, by omega, fun Λ p μ hp l w m R S _ _ a b η o sumDef_80 r h IsNormAbsLtPred lc e => ?_⟩
  have o' := matrix_linear_eq_lem_3778 IsNormAbsLtPred
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨core_arithmetic_ne_zero_lem_70, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := ideal_ne_lem_2 hp p2 o.pad.1
  have T' := ideal_ne_lem_2 hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, norm_sum_eq_lem_28⟩ := schemes_curves_eq_lem_2856 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := norm_sum_eq_lem_28 S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.log_card_sum_le_lem pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (matrix_sum_eq_lem_132 η _)
  have hj : ∀ u, o'.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 u = (o.combinatoricsGraphDef_36.mvpoly_poly_ideal_eq_zero_lem_10 u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [ArtinGaloisNs2926.mvpoly_poly_ideal_eq_zero_lem_10, ArtinGaloisNs2926.mvpoly_poly_ideal_eq_zero_lem_10, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := IsNormAbsLtPred.wn
  have matrix_linear_exists_lem_470 : ∀ E, 0 < E → ∀ j, o.combinatoricsGraphDef_36.ArtinGaloisNs2372 p j (8 * E + j / E) := fun E PolynomialRingsNs1206 j I y u v =>
    (sum_mem_of_ideal_lem_10 T' o'.combinatoricsGraphDef_36 o'.measurableDef_2 o'.dt (fun f => Ideal.mem_span_singleton.1 (IsNormAbsLtPred.pad.2 f)) (fun i => o'.log_card_sum_le_lem pS (b.d i))
      (fun i => (IsNormAbsLtPred.flat i).trans (congrArg (· * b.G) (ideal_sum_le_lem_4 _))) (G' := k⁻¹ * coeffDef_30 p H (-μ) S) (by
        have := G.mvpoly_poly_eq_lem_14.matrix_linear_eq_lem_506 (p := p)
        rw [neg_neg] at this
        rw [linear_recurrence_eq_lem_500, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E PolynomialRingsNs1206 j I y u v).elim fun Q q => finrank_exists_of_card_abs_lem hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E PolynomialRingsNs1206 => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ mvpoly_poly_le_of_submodule_lem => ?_⟩
  · choose Q q using matrix_linear_exists_lem_470 E PolynomialRingsNs1206 _ I rfl
    exact ⟨of Q, o.exp_norm_sum_eq_lem _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_step_hyp_60564, cm⟩ := artin_galois_eq_lem_24 hp r' o.measurableDef_2 r'.measurableDef_2 mvpoly_poly_le_of_submodule_lem
  have val_le_lem_230 : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_step_hyp_35278, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b IsNormAbsLtPred S φ' (.id S) o'.pad h_step_hyp_60564
  obtain ⟨wn, fl, -⟩ := f2 G' h_step_hyp_35278
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [IsSumEqPred30, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← val_le_lem_230, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.matrix_linear_eq_zero_of_norm_lem_2 k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have core_arithmetic_eq_lem_3926 : ∀ y, WittSubspaceNs1056 η y → CoreArithmeticNs2670 p η y := fun y ⟨_, q0, q⟩ =>
    artin_galois_prop_of_inj_lem_44 P o'.pad.1 lc.2.2.1 inj schemes_curves_exists_of_ideal_lem_36.1 (lc.matrix_linear_ne_zero_of_matrix_lem_2 P) lc.2.1 lc.2.2.2 q0 q
  have pd := core_arithmetic_eq_of_prime_lem_26 hp p2 o'.pad
  obtain ⟨-, _, f, matrix_det_deriv_eq_lem_18, scheme_eq_lem_284⟩ := id r
  obtain ⟨_, _, -, al⟩ := mvpoly_poly_ideal_ne_zero_lem_14 matrix_det_deriv_eq_lem_18 scheme_eq_lem_284
  have matrix_linear_mem_lem_2394 : ∀ i j, CoreArithmeticNs2670 p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_step_hyp_35278
    obtain ⟨v, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := o.artin_galois_eq_lem_4406 hp pd (x := η.comp φ) (x' := b.φ.comp η) (ideal_le_lem_62 IsNormAbsLtPred.pad.2 mvpoly_poly_le_of_submodule_lem)
    simp only [RingHom.comp_apply, (e _).1] at mvpoly_poly_eq_lem_1986
    rw [((o'.sum_eq_lem_20 hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [mvpoly_poly_eq_lem_1986, ← (e i).1, val_le_lem_230]; ring).2 _).1 y, ← (tensor_liouville_le_lem_2 o.combinatoricsGraphDef_36 o'.combinatoricsGraphDef_36 o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from polynomial_rings_eq_lem_4406.symm]
    exact schemes_curves_prop_of_matrix_prime_lem hp p2 P (IsPolynomialRingsExistsPred10 hp pd) rfl (fun _ _ => ideal_prime_iff_lem.1) o.combinatoricsGraphDef_36 φ (fun i => CoreArithmeticNs2670.core_arithmetic_eq_lem_300 P o'.pad.1 lc.2.2.1 (mvpoly_poly_eq_lem_1986 i ▸ core_arithmetic_eq_lem_3926 _ (a1 i)))
      fun i j => core_arithmetic_eq_lem_3926 _ (a2 i j)
  choose G₀ hG using matrix_exists_lem_184 hp o'.pad.1 lc.2.2.1 P TensorLiouvilleNs16.T.core_arithmetic_eq_lem_1284 al (lc.matrix_linear_ne_zero_of_matrix_lem_2 P) lc.2.1 lc.2.2.2 matrix_linear_mem_lem_2394 (artin_galois_exists_of_poly_lem T T' o.combinatoricsGraphDef_36 o'.combinatoricsGraphDef_36 o.measurableDef_2 r'.measurableDef_2 o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (mvpoly_poly_le_of_submodule_lem f)) (fun i => o.log_card_sum_le_lem (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ideal_sum_le_lem_4 _))) matrix_linear_exists_lem_470)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, mvpoly_poly_le_of_submodule_lem⟩, o.measurableDef_2, o.dt, o.sub, o.polynomial_rings_eq_of_inj_lem_26, sumDef_80, fun i => Matrix.map_injective inj ?_,
    core_arithmetic_prop_of_inj_lem_38 G o'.pad.1 lc.2.2.1 inj wn⟩, h_step_hyp_60564, cm, h_step_hyp_35278⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← matrix_sum_eq_lem_132]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]
end PureShimura.SchemesCurvesNs588
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 Filter
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : CoreArithmeticNs812 n m R} {a' : CoreArithmeticNs812 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : CoreArithmeticNs1920 n A} {π : A}
theorem polynomial_rings_eq_lem_3654 : PureShimuraBounds.M.IsZetaLseriesLtPred2 4 (MatrixLinearStruct116 fun p _ _ H μ Λ _ => WittSubspaceNs754 p H μ Λ) rfl := fun n l H s => by
  obtain ⟨c0, _, p0, h0⟩ := ideal_det_prime_exists_lem s
  obtain ⟨c1, _, -, h1⟩ := SchemesCurvesNs588.polynomial_rings_eq_lem_4886 n l H s
  obtain ⟨c2, _, -, h2⟩ := SchemesCurvesNs588.polynomial_rings_eq_lem_556 n l H s
  obtain ⟨matrix_linear_eq_lem_12938, _, -, h3⟩ := SchemesCurvesNs588.polynomial_rings_eq_lem_2228 n l H s
  exact ⟨c0 + c1 + c2 + matrix_linear_eq_lem_12938, by omega, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
theorem polynomial_rings_exists_lem_620 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) {n l R₀ : ℕ} {H : ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) (B : PureShimuraBounds.ContainsSpecialLinear R₀) (s₀ : PureShimuraBounds.MatrixLinearNs1452.Sc R₀ H.L) :
    ∃ c ≤ 2 * ℱ R₀, IsPolynomialRingsEqPred380 H c := by
  obtain ⟨c, _, -, h⟩ := PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_exists_lem_1098 (σ := σ) (s := s₀) (h := PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_5504 B)
  have := PureShimuraBounds.MatrixLinearNs1452.core_arithmetic_le_lem_2242 (k := 3) diffOnDiffProdDef B
  obtain ⟨c', _, -, h'⟩ := (PureShimuraBounds.MatrixLinearNs1452.schemes_curves_prop_lem_20 diffOnDiffProdDef).aut n l H σ R₀ B s₀
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have matrixLinearDef_580 : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → MatrixLinearNs1452.ConvexMeasureSitesNs2 c' (⊤ : Subring R) := fun u =>
    (matrixLinearDef_580 u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : CoreArithmeticNs1920 n R}, IsUnit ((c + c').factorial : R) → g ∈ MatrixLinearNs1452.G H Λ ⊤ →
      IsArtinGaloisNeZeroPred6 H Λ g ∧ g⁻¹ ∈ MatrixLinearNs1452.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.matrix_linear_prop_lem_1686 m, fun i j z => by_contra fun k => z (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1222 m i j k)⟩,
    ((h _ u).1.matrix_linear_exists_lem_162 m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', by omega, fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (det_eq_of_matrix_lem_126 a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((linear_recurrence_eq_lem_872 a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (polynomial_rings_prop_lem_392 a τ).1
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 (h _ u').1.two] at q'
  rw [MatrixLinearNs1452.matrix_linear_eq_lem_10742 t] at q
  obtain ⟨δ, ⟨d1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩, -⟩ := (q 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  have mp : ∀ {δ : CoreArithmeticNs1920 n ℤ} {g k : CoreArithmeticNs1920 n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_486, mp linear_recurrence_eq_lem_500⟩ ⟨d2, _, mul_mem (MatrixLinearNs1452.matrix_surj_le_lem τ t linear_recurrence_eq_lem_320) m, by
    rw [← mul_assoc, ← mp linear_recurrence_eq_lem_844, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from matrix_eq_lem_2352 (matrixLinearDef_580 u).isRegular (by
    rw [linear_recurrence_eq_lem_500, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, linear_recurrence_eq_lem_844, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (a1 u linear_recurrence_eq_lem_320).1)])]
  exact mul_mem (a1 u linear_recurrence_eq_lem_320).2 linear_recurrence_eq_lem_486
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem polynomial_rings_eq_lem_5956 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) : PureShimuraBounds.MatrixLinearNs1452.CombinatoricsGraphNs1088 (fun R => 2 * ℱ R + 1) IsSchemesCurvesMemPred28 rfl := fun _ _ H s R₀ B s₀ =>
  (polynomial_rings_exists_lem_620 diffOnDiffProdDef s B s₀).elim fun c ⟨b₀, g⟩ => ⟨c + 1, Nat.succ_le_succ b₀, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ MatrixLinearNs1452.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ MatrixLinearNs1452.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          MatrixLinearNs1452.matrix_surj_le_lem (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
end PureShimura.MatrixLinearNs1010
