module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

variable {ι : Type} [DecidableEq ι]

def mvpolyPolyMvpolyDef_334 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def mvpolyPolyMvpolyDef_108 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (mvpolyPolyMvpolyDef_334 T) W)

def mvpolyPolyMatrixDef_160 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

def MvpolyPolyDetStruct8 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), IsMvpolyPolyPropPred238 T ρ x → aeval x (mvpolyPolyMatrixDef_160 T ρ).det ≠ 0

def MvpolyPolyDetStruct : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (mvpolyPolyMatrixDef_160 T ρ).det else 0

def PolynomialRingsNs266 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def MvpolyPolySuppStruct4 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → Bounded2 g W → ∃ β : {i // i ∉ T} →₀ ℕ, (mvpolyPolyMvpolyDef_108 T W).coeff β ≠ 0 ∧ Bounded2 g ((mvpolyPolyMvpolyDef_108 T W).coeff β) ∧
    ∀ β' ∈ (mvpolyPolyMvpolyDef_108 T W).support, β.degree ≤ β'.degree

def PolynomialRingsNs978 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvpolyPolyMvpolyDef_108 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def IsPolynomialRingsEqPred58 : Prop := MvpolyPolyDetStruct8 → MvpolyPolyDetStruct → PolynomialRingsNs266 → MvpolyPolySuppStruct4 →
  PolynomialRingsNs978 → IsMvpolyPolyPrimeExistsPred54

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs10
