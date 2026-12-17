import Proofs.Scheme.SchemeNumberFieldMvpoly

namespace AuxNs4304

open SchemeGaloisNs CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AuxStruct297} {A : AuxNs4256 K} {ι : Type} {c : AuxNs6103 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

structure AuxNs3603 (c : AuxNs6103 A.X ι) (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left) : Prop where
  proper : IsProper G.hom
  flat : Flat G.hom
  aux_sym_7162 : IsPullback j A.X.hom G.hom (schemeRingHomDef_27 O.subtype)
  points : ∀ (F : Type) [Field F] (i : K →+* F) (R : Subring F) [IsLocalRing R] (P : aux_sym_3628 A i), (∀ a ∈ O, i a ∈ R) →
    ((∃ Q : Spec (.of R) ⟶ G.left, schemeRingHomDef_27 R.subtype ≫ Q = P.aux_decl_92 ≫ j) ↔
      ∃ x, c.AuxNs2941 P.aux_decl_92 x ∧ AuxNs48 R x 1)
  aux_sym_10633 : ∀ y : G.left, ∃ (U : G.left.Opens) (k : ι) (φ : MvPolynomial ι O →+* Γ(G.left, U)), y ∈ U ∧
    IsAffineOpen U ∧ Function.Surjective φ ∧ j ⁻¹ᵁ U = c.domain k ∧ ∀ (F : Type) [Field F] (i : K →+* F) (P : aux_sym_3628 A i) x,
      c.AuxNs2941 P.aux_decl_92 x → x k = 1 → ∀ p, ev (P.aux_decl_92 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p

open MonObj in
def schemeDef_64 (j : A.X.left ⟶ G.left) (d : G ⊗ G ⟶ G) : Prop := ∀ {T : Over (Spec (.of K))} (P Q : T ⟶ A.X)
  (s : T.left ⟶ (G ⊗ G).left), s ≫ (fst G G).left = P.left ≫ j → s ≫ (snd G G).left = Q.left ≫ j →
    s ≫ d.left = (P / Q).left ≫ j

end AuxNs4304
