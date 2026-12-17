module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32
public import Proofs.MvPolynomial.Mvpoly
public import Proofs.NumberField.NumberFieldMvpolyMatrix4
public import Proofs.NumberField.NumberFieldMvpoly6
public import Proofs.NumberField.NumberFieldMvpolyMatrix53
public import Proofs.NumberField.NumberFieldMvpolyFinrank2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AuxNs6025 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (φ : InfinitePlace E → ℝ),
    ∑ v : InfinitePlace F, (v.mult : ℝ) * φ (v.comap (algebraMap E F)) = finrank E F * ∑ w : InfinitePlace E, (w.mult : ℝ) * φ w

def AuxNs4366 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E), x ≠ 0 →
    ∑ᶠ v : FinitePlace F, log (⨆ i, v.val (x i : F)) = finrank E F * ∑ᶠ w : FinitePlace E, log (⨆ i, w.val (x i))

def intermediateFieldNumberFieldFinrankDef_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : IntermediateField ℚ F) (ι : Type) [Finite ι] (x : ι → E),
    logHeight (fun i => (x i : F)) = finrank E F * logHeight x

def AuxNs2331 : Prop := AuxNs6025 → AuxNs4366 → intermediateFieldNumberFieldFinrankDef_22

def AuxNs4115 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AuxNs2124 F δ) (c : F), c ≠ 0 →
    (∀ e m, c * (f.form e).coeff m ∈ E) → ∃ h : AuxNs2124 E δ, ∀ e, (h.form e).map (algebraMap E F) = C c * f.form e

def AuxNs3017 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AuxNs2124 F δ) (h : AuxNs2124 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      ∀ x : Fin 2 → E, h.auxDef_7416 x ↔ f.auxDef_7416 (fun i => (x i : F))

def intermediateFieldAlgHomDef_6 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (E : IntermediateField ℚ F) (δ : ℕ) (f : AuxNs2124 F δ) (h : AuxNs2124 E δ) (c : F),
    c ≠ 0 → (∀ e, (h.form e).map (algebraMap E F) = C c * f.form e) →
      (∀ t : F, f.auxDef_7416 ![t, 1] → t ∈ E) → ∀ B, h.auxDef_2468 B → f.auxDef_2468 B

def AuxNs5877 : Prop := AuxNs3017 → auxDef_13398 → intermediateFieldAlgHomDef_6

def intermediateFieldNumberFieldAlgHomDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : AuxNs2124 F δ) (c : F)
    (h : AuxNs2124 (IntermediateField.adjoin ℚ {t : F | f.auxDef_7416 ![t, 1]}) δ),
    numberFieldDef_162 f → c ≠ 0 → (∀ e, (h.form e).map (algebraMap _ F) = C c * f.form e) → h.AuxNs285

def auxDef_698 : Prop := AuxNs3017 → AuxNs2743 → intermediateFieldNumberFieldFinrankDef_22 → intermediateFieldNumberFieldAlgHomDef_8

def AuxNs5061 : Prop :=
  auxDef_9661 → numberFieldDef_163 → subfieldCoeffDef → AuxNs4115 → intermediateFieldAlgHomDef_6 → intermediateFieldNumberFieldAlgHomDef_8 → AuxNs353

end aux_sym_5167.AuxNs1607
