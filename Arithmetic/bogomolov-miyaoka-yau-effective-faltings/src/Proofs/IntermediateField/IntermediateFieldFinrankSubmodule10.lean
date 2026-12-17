import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom16

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField AuxNs4657

def finrankDef_39 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F), derivationDef_81 X →
  aux_sym_2928 k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def finrankAlgHomDef : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [AuxNs699 k F]
  [AuxNs699 k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def ringHomAlgHomComplexDef_21 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), AuxNs5990 i.toRingHom j → ∀ X : Frame Ω' F', derivationDef_81 X

def AuxNs781 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  (∀ c, algebraMap Ω F c ∈ aux_sym_10631 Ω F ↔ c ∈ aux_sym_3255 Ω F) ∧ Submodule.span Ω (aux_sym_10631 Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ aux_sym_10631 Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ aux_sym_3255 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def AuxNs96 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : aux_sym_10631 Ω F →+* K),
    (∀ (c : Ω) (f : aux_sym_10631 Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : aux_sym_10631 Ω F, j f.1 = p f

def AuxNs98 : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∃ t ∈ aux_sym_10631 Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def finrankAlgHomComplexDef : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], AuxNs1018 Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    AuxNs311 L t → ∀ (N : AuxNs345 L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def intermediateFieldFinrankComplexDef : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], AuxNs1018 Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure AuxStruct41 : Prop where
  aux_sym_5632 : AuxNs2638
  pairing : auxDef_126
  derive : auxDef_10453
  fld_62 : auxDef_12040
  ext : auxDef_7923
  aux_sym_3575 : auxDef_6647
  fld_971 : ringHomAlgHomComplexDef_16
  aux_sym_8187 : AuxNs3684
  square : AuxNs161
  aux_sym_9598 : algHomDef_17
  descend : AuxNs2800
  fld_1241 : intermediateFieldAlgHomDef_7

def auxDef_11833 : Prop := AuxStruct41 → finrankDef_39
def auxDef_8409 : Prop := AuxStruct41 → finrankAlgHomDef
def auxDef_3809 : Prop := AuxStruct41 → ringHomAlgHomComplexDef_21
def auxDef_9797 : Prop := AuxStruct41 → ringHomAlgHomComplexDef_21 → AuxNs781
def auxDef_13391 : Prop := AuxStruct41 → AuxNs781 → AuxNs96
def auxDef_5094 : Prop := AuxStruct41 → ringHomAlgHomComplexDef_21 → AuxNs781 → AuxNs98
def auxDef_6485 : Prop := AuxStruct41 → AuxNs203 → finrankDef_39 → finrankAlgHomDef → ringHomAlgHomComplexDef_21 → AuxNs781 → AuxNs96 → finrankAlgHomComplexDef
def auxDef_8297 : Prop := AuxStruct41 → AuxNs781 → AuxNs98 → intermediateFieldFinrankComplexDef
def auxDef_10257 : Prop := AuxStruct41 → ringHomAlgHomComplexDef_21 → AuxNs781 → auxDef_4237

end aux_sym_5167.AuxNs6291.AuxNs395
