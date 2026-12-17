module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs5268
open MvPolynomial aux_sym_5167.V.aux_sym_7037

def aux_sym_636 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def auxDef_10650 {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def mvpolyPolyOptionDef_6 {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ aux_sym_636 ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → aux_sym_636 ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), auxDef_10650 ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev mvpolyPolyIdealDef_15 (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev mvpolyRingHomAlgHomDef (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* mvpolyPolyIdealDef_15 W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (mvpolyPolyIdealDef_15 W den)).comp (Ideal.Quotient.mk _)

def mvpolyIdealRingHomDef_15 {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* mvpolyPolyIdealDef_15 W den :=
  eval₂Hom ((mvpolyRingHomAlgHomDef W den).comp (Polynomial.C.comp C)) fun l =>
    mvpolyRingHomAlgHomDef W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure AuxNs8 {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  aeval_eval_fld : W.eval₂ (aeval base).toRingHom P ∈ J
  aeval_eval_fld_2 : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  fld_944 : ∀ F ∈ J, mvpolyIdealRingHomDef_15 W den num F = 0
  poly_fld_9 : ∀ j, mvpolyIdealRingHomDef_15 W den num (base j) = mvpolyRingHomAlgHomDef W den (Polynomial.C (X j))
  poly_fld_14 : mvpolyIdealRingHomDef_15 W den num P = mvpolyRingHomAlgHomDef W den Polynomial.X

end Loc
end aux_sym_5167.AuxNs2876.AuxNs5268
