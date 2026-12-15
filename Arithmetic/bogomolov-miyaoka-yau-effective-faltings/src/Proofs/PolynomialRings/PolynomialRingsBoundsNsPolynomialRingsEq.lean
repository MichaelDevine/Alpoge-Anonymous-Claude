import Proofs.PolynomialRings.PolynomialRingsBoundsNsBoundsMvpolyPolySupp
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
open Arithmetic2.EffectiveForm MvPolynomial
open scoped Classical

variable (MatrixLinearStruct158 : V.EffectiveForm.CombinatoricsGraphNs518) (D : ArtinGaloisStruct68) {Γ : ComplexAnalyticNs64}
include MatrixLinearStruct158 D

theorem polynomial_rings_eq_lem_150 {m : Γ.P → ℤ} (hm : ArtinGaloisNs2378 m) : PolynomialRingsNs1346 Γ fun π _ => (m π : ℂ) := polynomial_rings_eq_lem_1518 MatrixLinearStruct158 D hm

theorem polynomial_rings_eq_lem_5414 {n : Γ.P → ℕ} (hn : ArtinGaloisNs2378 n) : PolynomialRingsNs1346 Γ fun π _ => (n π : ℂ) :=
  (polynomial_rings_eq_lem_1518 MatrixLinearStruct158 D (m := fun π => (n π : ℤ)) hn.polynomial_rings_eq_lem_1256).congr fun _ _ => (Int.cast_natCast _).symm

theorem polynomial_rings_eq_lem_1756 : PolynomialRingsNs1346 Γ fun _ _ => (0 : ℂ) :=
  (polynomial_rings_eq_lem_1518 MatrixLinearStruct158 D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem polynomial_rings_eq_lem_182 : PolynomialRingsNs1346 Γ fun _ _ => (1 : ℂ) :=
  (polynomial_rings_eq_lem_1518 MatrixLinearStruct158 D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_566 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    PolynomialRingsNs1346 Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (polynomial_rings_eq_lem_1770 (polynomial_rings_eq_lem_4830 h) (polynomial_rings_eq_lem_4830 h'))

theorem polynomial_rings_eq_lem_1188 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs1346 Γ fun π x => φ π x + ψ π x :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_566 MatrixLinearStruct158 D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem polynomial_rings_eq_lem_4860 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs1346 Γ fun π x => φ π x - ψ π x :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_566 MatrixLinearStruct158 D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem polynomial_rings_eq_lem_2626 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs1346 Γ fun π x => φ π x * ψ π x :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_566 MatrixLinearStruct158 D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem polynomial_rings_eq_lem_5978 {φ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) : PolynomialRingsNs1346 Γ fun π x => -φ π x :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_566 MatrixLinearStruct158 D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem polynomial_rings_eq_lem_6044 {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : PolynomialRingsNs1346 Γ φ) (hn : ArtinGaloisNs2378 n) : PolynomialRingsNs1346 Γ fun π x => φ π x ^ n π :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D (W := fun _ => Unit) (fun π => X () ^ n π)
    (polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => mvpoly_poly_eq_lem_2074 MatrixLinearStruct158 (mvpoly_poly_eq_lem_126 MatrixLinearStruct158 _) _) (polynomial_rings_eq_lem_4830 h)).congr
    fun _ _ => by simp

omit MatrixLinearStruct158 D in
theorem matrix_sum_iff_lem (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem polynomial_rings_eq_lem_6762 {φ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) : PolynomialRingsNs1346 Γ fun π x => (φ π x)⁻¹ :=
  polynomial_rings_prop_lem_1388 D fun _ ρ _ ha => (D.or (polynomial_rings_eq_lem_3540 D (polynomial_rings_eq_lem_2626 MatrixLinearStruct158 D ha (h.pull ρ)) (polynomial_rings_eq_lem_182 MatrixLinearStruct158 D))
    (D.and (polynomial_rings_eq_lem_3540 D (h.pull ρ) (polynomial_rings_eq_lem_1756 MatrixLinearStruct158 D)) (polynomial_rings_eq_lem_3540 D ha (polynomial_rings_eq_lem_1756 MatrixLinearStruct158 D)))).congr fun _ _ => matrix_sum_iff_lem _ _

theorem polynomial_rings_eq_lem_1600 {φ ψ : ∀ π, Γ.X π → ℂ} (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs1346 Γ fun π x => φ π x / ψ π x :=
  (polynomial_rings_eq_lem_2626 MatrixLinearStruct158 D h (polynomial_rings_eq_lem_6762 MatrixLinearStruct158 D h')).congr fun _ _ => div_eq_mul_inv _ _

omit MatrixLinearStruct158 in
theorem polynomial_rings_eq_lem_436 {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : PolynomialRingsNs30 Γ R)
    (h : PolynomialRingsNs1346 Γ φ) (h' : PolynomialRingsNs1346 Γ ψ) : PolynomialRingsNs1346 Γ fun π x => if R π x then φ π x else ψ π x :=
  polynomial_rings_prop_lem_1388 D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (polynomial_rings_eq_lem_3540 D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (polynomial_rings_eq_lem_3540 D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
