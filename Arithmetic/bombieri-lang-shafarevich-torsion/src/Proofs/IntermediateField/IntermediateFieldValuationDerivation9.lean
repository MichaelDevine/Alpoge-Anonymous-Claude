module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev aux_sym_5890 (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def aux_decl_974 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : aux_sym_5890 v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def AuxNs2541 : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def AuxNs2787 : Prop := AuxNs930 → valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : ValuationNnrealStruct s v T), Subfield.closure (Set.range (fun y : aux_sym_5890 v => y ^ s.p) ∪
    Set.range fun i => aux_decl_974 v (T i) (h.frame.mem i)) = ⊤

def derivationKaehlerSumDef_2 : Prop := AuxNs1400 → valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : AuxNs564 v T), AuxNs3083 s v → ∃ D : Fin g → Derivation ℤ (aux_sym_5890 v) (aux_sym_5890 v),
    (∀ i j, D i (aux_decl_974 v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D aux_sym_7787 F f = ∑ j, a j • KaehlerDifferential.D aux_sym_7787 F (T j) →
        ∀ j, D j (aux_decl_974 v f hf) = aux_decl_974 v (a j) (ha j)

end aux_sym_5167.aux_sym_6953.Dual.AuxNs5030
