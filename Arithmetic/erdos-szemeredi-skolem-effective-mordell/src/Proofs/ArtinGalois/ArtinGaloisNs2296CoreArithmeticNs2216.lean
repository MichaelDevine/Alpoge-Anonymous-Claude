module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev CoreArithmeticNs2216 (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def polynomialRingsDef_1170 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : CoreArithmeticNs2216 v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def ArtinGaloisNs1118 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def ArtinGaloisNs1222 : Prop := ArtinGaloisNs320 → ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : ArtinGaloisStruct134 s v T), Subfield.closure (Set.range (fun y : CoreArithmeticNs2216 v => y ^ s.p) ∪
    Set.range fun i => polynomialRingsDef_1170 v (T i) (h.frame.mem i)) = ⊤

def IsSumExistsPred112 : Prop := MatrixLinearRelationsNs → ArtinGaloisStruct556 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : IsFrame v T), CoreArithmeticNs1794 s v → ∃ D : Fin g → Derivation ℤ (CoreArithmeticNs2216 v) (CoreArithmeticNs2216 v),
    (∀ i j, D i (polynomialRingsDef_1170 v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D ArtinGaloisStruct462 F f = ∑ j, a j • KaehlerDifferential.D ArtinGaloisStruct462 F (T j) →
        ∀ j, D j (polynomialRingsDef_1170 v f hf) = polynomialRingsDef_1170 v (a j) (ha j)

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2296
