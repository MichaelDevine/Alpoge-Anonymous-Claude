module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
open MvPolynomial Arithmetic2.V.EffectiveForm

def abelianHeightsDef_36 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def IsMvpolyPolyEqZeroPred44 {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def IsMvpolyPolyPropPred206 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ abelianHeightsDef_36 ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → abelianHeightsDef_36 ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), IsMvpolyPolyEqZeroPred44 ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev MvpolyPolyIdealStruct96 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev mvpolyPolyMvpolyDef_6 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* MvpolyPolyIdealStruct96 W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (MvpolyPolyIdealStruct96 W den)).comp (Ideal.Quotient.mk _)

def mvpolyPolyMvpolyDef_118 {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* MvpolyPolyIdealStruct96 W den :=
  eval₂Hom ((mvpolyPolyMvpolyDef_6 W den).comp (Polynomial.C.comp C)) fun l =>
    mvpolyPolyMvpolyDef_6 W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure PolynomialRingsNs4 {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  val_fld_1216 : W.eval₂ (aeval base).toRingHom P ∈ J
  prop_fld_474 : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  prop_fld_704 : ∀ F ∈ J, mvpolyPolyMvpolyDef_118 W den num F = 0
  prop_fld_1114 : ∀ j, mvpolyPolyMvpolyDef_118 W den num (base j) = mvpolyPolyMvpolyDef_6 W den (Polynomial.C (X j))
  val_fld_5976 : mvpolyPolyMvpolyDef_118 W den num P = mvpolyPolyMvpolyDef_6 W den Polynomial.X

end Loc
end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs1762
