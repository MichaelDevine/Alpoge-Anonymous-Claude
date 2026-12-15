import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι : Type} {c : WittSubspaceNs1084 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure SchemesCurvesNs520 (c : WittSubspaceNs1084 A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  generic : IsPullback j A.X.hom G.hom (specMap O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : ArtinGaloisNs1088 A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, specMap R.subtype ≫ Q = P.artinGaloisDef_16 ≫ j) ↔
      ∃ x, c.SchemesCurvesNs414 P.artinGaloisDef_16 x ∧ CoreArithmeticNs18 R x 1)
  artin_galois_iff_of_mvpoly_poly_lem_72 : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : ArtinGaloisNs1088 A i) x,
      c.SchemesCurvesNs414 P.artinGaloisDef_16 x → x k = 1 → ∀ p, ev (P.artinGaloisDef_16 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def IsSchemesCurvesEqPred106 (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end CoreArithmeticNs2522
