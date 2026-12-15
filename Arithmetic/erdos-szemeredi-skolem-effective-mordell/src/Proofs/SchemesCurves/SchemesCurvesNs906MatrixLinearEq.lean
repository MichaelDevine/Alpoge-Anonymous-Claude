import Proofs.SchemesCurves.CoreArithmeticNs2408CoeffNeZero

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
open CategoryTheory AlgebraicGeometry MvPolynomial CoreArithmeticNs2522

def IsMatrixLinearEqPred1636 {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : SchemesCurvesNs446 (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, IsCoeffNeZeroPred4 M Q e y) ∧
    ∀ e y, IsCoeffNeZeroPred4 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', IsCoeffNeZeroPred4 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def PointBounds : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : SchemesCurvesNs446 (Ideal.span {f})),
  f.IsHomogeneous d₀ → IsMatrixLinearEqPred1636 M

def PolynomialRingsNs4 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : SchemesCurvesNs446 (Ideal.span {f})),
  f.IsHomogeneous d₀ → IsMatrixLinearEqPred1636 M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, IsCoeffNeZeroPred4 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → IsCoeffNeZeroPred4 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem schemes_curves_mem_lem_314 (hP : PointBounds) (hM : PolynomialRingsNs4) : SchemesCurvesNs906 := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
