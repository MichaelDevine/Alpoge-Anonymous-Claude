import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.PolynomialRings.MatrixLinearNs2644ThreeSiteGhz
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.MatrixLinearNs2644
open MvPolynomial PureShimuraBounds.PolynomialRingsNs274

theorem IsMvpolyPolyCoeffNeZeroPred (K : Type) [Field K] : ArtinGaloisNs2186 K fun α β _ _ R => ∀ (a : α) (b : β), IsArtinGaloisEqPred1018 K R a → ArtinGaloisNs2632 K R a b → IsArtinGaloisEqPred1018 K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ tensorPower R := (Nat.le_mul_self _).trans (sqrt_norm_sum_le_lem R)
  have q := polynomial_rings_prop_of_mvpoly_poly_lem_34 (σ := Unit) (τ := MatrixLinearNs44.ι K α ⊕ Unit) (R := tensorPower R) (f := Sum.elim (fun i => C (MatrixLinearNs44.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold diff_deriv_eq_lem at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_1476 (h i) (matrix_linear_exists_lem_1464 R)), mvpoly_poly_eq_lem_2430 (by omega)⟩) (polynomial_rings_eq_lem_1320 s (matrix_linear_exists_lem_1464 R))
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := threeSiteGhzOrWittVar (bind₁ (Sum.elim (fun i => C (MatrixLinearNs44.e (K := K) a i)) X) (P : MvPolynomial (MatrixLinearNs44.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (core_arithmetic_ne_zero_lem_70 u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := polynomial_rings_prop_of_mvpoly_poly_lem_120 ((show 2 ≤ tensorPower R by omega).trans (polynomial_rings_le_lem_384 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact polynomial_rings_le_lem_1476 this (mvpoly_poly_le_lem_174 g)
theorem linear_recurrence_eq_of_computable_lem {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 (tensorPower^[4] (tensorPower^[4] R)) z.re :=
  polynomial_rings_eq_of_coeff_lem_18 Complex.ofRealHom ((polynomial_rings_eq_lem_4386 z).symm.subst (motive := PolynomialRingsNs410 _) (card_sum_le_lem_134 (polynomial_rings_le_lem_932 h (coeff_ne_zero_lem_18 _ h) l)
    (polynomial_rings_le_lem_1476 (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_of_abs_lem_8 (by simpa using Int.ofNat_le.2 l) (by omega))) (polynomial_rings_le_lem_384 4 R)) (l.trans (polynomial_rings_le_lem_384 4 R))))
theorem artin_galois_ne_zero_of_mvpoly_poly_lem_36 : IsPolynomialRingsEqPred330 := ⟨IsMvpolyPolyCoeffNeZeroPred ℂ, IsMvpolyPolyCoeffNeZeroPred ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold ContainsSpecialLinear at g; omega
  have i : PolynomialRingsNs410 R Complex.I := matrix_linear_eq_zero_lem_2 l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := linear_recurrence_eq_of_computable_lem l h
    rw [← Function.iterate_add_apply] at this
    exact polynomial_rings_le_lem_1476 this (mvpoly_poly_le_lem_174 g)
  · have := linear_recurrence_eq_of_computable_lem (l.trans (polynomial_rings_le_lem_384 4 R)) (card_sum_le_lem_134 h (coeff_ne_zero_lem_18 (starRingEnd ℂ) i) l)
    rw [← polynomial_rings_eq_lem_5342, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact polynomial_rings_le_lem_1476 this (mvpoly_poly_le_lem_174 g)
  · have := polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 (coeff_ne_zero_lem_18 Complex.ofRealHom (h (0 : Fin 2))) (polynomial_rings_le_lem_384 4 R))
      (card_sum_le_lem_134 (coeff_ne_zero_lem_18 Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (polynomial_rings_le_lem_384 4 R))
    rw [← Function.iterate_add_apply] at this
    exact polynomial_rings_le_lem_1476 ((Complex.re_add_im z).subst (motive := PolynomialRingsNs410 _) this) (mvpoly_poly_le_lem_174 g)⟩

end PureShimuraBounds.K.MatrixLinearNs2644
