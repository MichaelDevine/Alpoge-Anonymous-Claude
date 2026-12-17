module
public import Proofs.NumberField.NumberFieldPolyFinrank25
public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.MvPolynomial.MvpolyEuclideanDist
public import Proofs.MvPolynomial.MvpolyPolyFinset21

@[expose] public section

namespace AuxNs3019.AuxNs1893

open AuxNs3904

theorem aux_lem_10608 {M : ℕ} (h : AuxNs2490 M) : auxDef_5190 := ⟨M, h⟩

theorem aux_lem_2093 {M : ℕ → ℕ} (h : AuxNs5176 M) : polyEvalDef_29 :=
  fun r hr => ⟨M r, h r hr⟩

theorem aux_lem_29279 {M : ℕ → ℕ} (h : AuxNs2961 M) : polyEvalDef_9 :=
  fun r hr => ⟨M r, h r hr⟩

theorem aux_lem_16888 {M : ℕ → ℕ} (h : AuxNs5601 M) : AuxNs3808.polyEvalDef_28 :=
  fun r hr => ⟨M r, h r hr⟩

theorem aux_lem_12822 {M : ℕ → ℕ} (h : AuxNs1816 M) :
    AuxNs3808.polyEvalDef_3 :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem aux_lem_17185 {M : ℕ} (h : AuxNs1234 M) :
    AuxNs3808.polyEvalDef_34 := ⟨M, h⟩

def numberFieldDef_91 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (AuxNs4182 F B → numberFieldDef_82 F) ∧
      (AuxNs5677 F B → numberFieldDef_139 F)) ∧
    ∀ B, AuxNs5248 B → polyPrimeEvalDef_13

def auxDef_10503 : Prop :=
  ∀ B, (AuxNs2116 B → euclideanDef_10) ∧ (AuxNs1776 B → euclideanDistDef)

def auxDef_2679 : Prop :=
  ∀ B, (AuxNs3415 B → euclideanDistDef_5) ∧ (AuxNs5092 B → mvpolyEuclideanEvalDef)

theorem aux_lem_8997 {B : ℕ → ℕ} (h : AuxNs5214 B) :
    AuxNs5266 B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def auxDef_1162 : Prop :=
  ∀ B, (AuxNs5266 B → euclideanDistDef_5) ∧ (AuxNs4697 B → euclideanDef_6) ∧
    (AuxNs2573 B → euclideanDistDef_4)

def auxDef_5998 : Prop :=
  (∀ B, (AuxNs2494 B → mvpolyEvalDef_38) ∧ (AuxNs5135 B → mvpolyEvalDef_8)) ∧
    ∀ b, AuxNs6078 b → mvpolyEvalDef_21

end AuxNs3019.AuxNs1893
