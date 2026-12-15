import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisExists
import Proofs.AbelianHeights.DualAbelianHeightsExists

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open CategoryTheory AlgebraicGeometry NumberField Neron Dual ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 MvPolynomial CoreArithmeticNs2522

def IsCoeffNeZeroPred4 {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : SchemesCurvesNs446 I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.artin_galois_eq_lem_7100 k ∧ (∀ o, α (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o)) = e o) ∧ ∀ i, y i = u * α (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))

def polynomial_rings_mem_of_has_deriv_deriv_lem {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def IsSchemesCurvesExistsPred144 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : SchemesCurvesNs602 K) (c : SchemesCurvesNs6 A.X (Fin 3)) (θ : SchemesCurvesNs36.CoreArithmeticNs1034 A ≃+ (W.baseChange AlgebraicNumbers).toProjective.Point), SchemesCurvesNs36.dim A = 1 ∧
    MvpolyPolyStruct304 A c W.polynomial ∧ ∀ P, ∃ y, c.ArtinGaloisNs1958 P.artinGaloisDef_16 y ∧ (θ P).point = ⟦y⟧

def SchemesCurvesCubicNs : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : SchemesCurvesNs602 K)
  (c : SchemesCurvesNs6 A.X (Fin 3)), IsUnit W.Δ → MvpolyPolyStruct304 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : SchemesCurvesNs446 (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : ArtinGaloisNs1088 A e) y, c.ArtinGaloisNs1958 P.artinGaloisDef_16 y →
        IsCoeffNeZeroPred4 M (P.artinGaloisDef_16 ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def MvpolyPolyStruct280 : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (polynomial_rings_mem_of_has_deriv_deriv_lem (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def MatrixLinearNs902 : Prop := MvpolyPolyStruct280 → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (polynomial_rings_mem_of_has_deriv_deriv_lem a).Point | n • P = 0}.Finite

def SchemesCurvesNs906 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : SchemesCurvesNs446 (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, IsCoeffNeZeroPred4 M Q e y) ∧
    ∀ e y, IsCoeffNeZeroPred4 M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', IsCoeffNeZeroPred4 M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, IsCoeffNeZeroPred4 M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → IsCoeffNeZeroPred4 M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def IsSchemesCurvesExistsPred42 {K : Type} [Field K] (A : AbelianVariety K) : Prop :=
  ∃ 𝒩 : SchemesCurvesNs618 A (𝓞 K), IsArtinGaloisPropPred92 𝒩

def IsSchemesCurvesExistsPred28 : Prop := IsSchemesCurvesExistsPred144 → SchemesCurvesCubicNs → MvpolyPolyStruct280 → MatrixLinearNs902 → SchemesCurvesNs906 →
  ∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : AbelianVariety K), A.dim = 1 ∧ IsSchemesCurvesExistsPred42 A

def IsSchemesCurvesExistsPred62 : Prop :=
  (∃ (K : AlgClosureLoc10) (_ : NumberField K) (A : AbelianVariety K), A.dim = 1 ∧ IsSchemesCurvesExistsPred42 A) → IsArtinGaloisExistsPred170

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
