module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416
public import Proofs.PolynomialRings.PolynomialRingsNs518AbelianHeightsNs48
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsNs1416
public import Proofs.PolynomialRings.PolynomialRingsNs518MatrixLinearNs112

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def WittSubspaceNs1066 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def ArtinGaloisNs2032 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def LogHeightFinrankStruct8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def WittSubspaceNs388 : Prop := WittSubspaceNs1066 → ArtinGaloisNs2032 → LogHeightFinrankStruct8

def ArtinGaloisNs1874 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AbelianHeightsNs180 F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : AbelianHeightsNs180 E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def ArtinGaloisNs1320 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AbelianHeightsNs180 F δ) (h : AbelianHeightsNs180 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.IsAbelianHeightsExistsPred148 x ↔ f.IsAbelianHeightsExistsPred148 (fun i => (x i : F))

def WittSubspaceStruct100 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AbelianHeightsNs180 F δ) (h : AbelianHeightsNs180 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.IsAbelianHeightsExistsPred148 ![t, 1] → t ∈ E) → ∀ B, h.IsNcardAbsLePred4 B → f.IsNcardAbsLePred4 B

def ArtinGaloisNs2696 : Prop := ArtinGaloisNs1320 → PolynomialRingsStruct434 → WittSubspaceStruct100

def AbsStruct54 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (c : F)
    (h : AbelianHeightsNs180 (IntermediateField.adjoin ℚ {t : F | f.IsAbelianHeightsExistsPred148 ![t, 1]}) δ),
    IsAbelianHeightsLePred78 f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.PolynomialRingsNs74

def IsWittSubspaceEqPred48 : Prop := ArtinGaloisNs1320 → PolynomialRingsNs900 → LogHeightFinrankStruct8 → AbsStruct54

def ArtinGaloisNs2312 : Prop :=
  PolynomialRingsStruct302 → PolynomialRingsStruct328 → CoeffStruct4 → ArtinGaloisNs1874 → WittSubspaceStruct100 → AbsStruct54 → MatrixLinearNs112

end Arithmetic2.PolynomialRingsNs518
