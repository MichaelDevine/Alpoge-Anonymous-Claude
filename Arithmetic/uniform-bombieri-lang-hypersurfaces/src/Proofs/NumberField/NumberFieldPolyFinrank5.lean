module
public import Proofs.NumberField.NumberFieldPlacePoly12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028
open Polynomial NumberField Height Module aux_sym_5167.AuxNs4620.Frame

def prodDef_21 : Prop := ∀ (K : Type) [Field K] {M : ℕ} (e : Fin M → K) (t : K), (∀ j, e j ≠ t) →
  polyEvalDef (∏ j, (X - C (e j))) t = ∏ j, (X - C (1 / (e j - t)))

def numberFieldFinrankProdDef : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    numberFieldPolyDef_25 (∏ j, (X - C (e j))) ≤ η → aux_decl_633 (∏ j, (X - C (e j))) 0 ≤ η →
      aux_decl_633 (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + aux_decl_633 (∏ j, (X - C (e j))) t)

def auxDef_8052 : Prop := numberFieldFinrankLogDef_24 → prodDef_21 → numberFieldFinrankProdDef

def AuxNs2326 : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def AuxNs5344 : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def AuxNs1385 : Prop :=
  numberFieldFinrankProdDef → AuxNs2326 → numberFieldFinrankAlgHomDef_16 → numberFieldPolyFinrankDef_26 → AuxNs5344 → numberFieldPolyFinrankDef_35

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
