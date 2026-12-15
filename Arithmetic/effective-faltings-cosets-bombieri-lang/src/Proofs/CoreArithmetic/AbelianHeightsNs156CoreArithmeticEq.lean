module
public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.TensorLiouville.AbelianHeightsNs156MetricCombinatoricsGraphNs176
public import Proofs.PolynomialRings.PolynomialRingsNs1300SumExistsPred94

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open MatrixLinearNs1572

theorem core_arithmetic_eq_lem_8210 {M : ℕ} (h : CoreArithmeticFieldNs10 M) : IsTensorLiouvilleExistsPred24 := ⟨M, h⟩

theorem core_arithmetic_eq_lem_1488 {M : ℕ → ℕ} (h : CoreArithmeticFieldNs32 M) : IsSeparableNatDegExistsPred4 :=
  fun r hr => ⟨M r, h r hr⟩

theorem core_arithmetic_eq_lem_22640 {M : ℕ → ℕ} (h : CoreArithmeticFieldNs16 M) : IsNatDegExistsPred8 :=
  fun r hr => ⟨M r, h r hr⟩

theorem core_arithmetic_eq_lem_13040 {M : ℕ → ℕ} (h : CoreArithmeticFieldNs40 M) : PolynomialRingsNs1300.IsSeparableNatDegExistsPred2 :=
  fun r hr => ⟨M r, h r hr⟩

theorem core_arithmetic_prop_lem_1514 {M : ℕ → ℕ} (h : CoreArithmeticFieldNs6 M) :
    PolynomialRingsNs1300.IsNatDegExistsPred :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem core_arithmetic_prop_lem_2048 {M : ℕ} (h : CoreArithmeticFieldNs2 M) :
    PolynomialRingsNs1300.IsSeparableNatDegExistsPred8 := ⟨M, h⟩

def CoreArithmeticStruct198 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (CoreArithmeticFieldNs24 F B → IsAbelianHeightsExistsPred92 F) ∧
      (CoreArithmeticFieldNs42 F B → IsAbelianHeightsExistsPred184 F)) ∧
    ∀ B, CoreArithmeticFieldNs36 B → IsPolyPrimeNatDegExistsPred

def IsCoreArithmeticEqPred2216 : Prop :=
  ∀ B, (CoreArithmeticFieldNs8 B → IsEuclidNcardNeZeroPred) ∧ (CoreArithmeticFieldNs4 B → IsEuclidNcardLePred)

def IsCoreArithmeticEqPred552 : Prop :=
  ∀ B, (CoreArithmeticFieldNs18 B → IsEuclidNcardExistsPred6) ∧ (CoreArithmeticFieldNs28 B → IsMvpolyPolyEuclidExistsPred)

theorem core_arithmetic_prop_lem_1064 {B : ℕ → ℕ} (h : CoreArithmeticFieldNs34 B) :
    CoreArithmeticFieldNs38 B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def IsCoreArithmeticEqPred214 : Prop :=
  ∀ B, (CoreArithmeticFieldNs38 B → IsEuclidNcardExistsPred6) ∧ (CoreArithmeticFieldNs26 B → IsEuclidEqPred2) ∧
    (CoreArithmeticFieldNs14 B → IsEuclidExistsPred4)

def IsCoreArithmeticEqPred1268 : Prop :=
  (∀ B, (CoreArithmeticFieldNs12 B → IsMvpolyPolyInjExistsPred10) ∧ (CoreArithmeticFieldNs30 B → IsMvpolyPolyInjExistsPred)) ∧
    ∀ b, CoreArithmeticFieldNs44 b → IsMvpolyPolyEuclidExistsPred2

end Corollaries.AbelianHeightsNs156
