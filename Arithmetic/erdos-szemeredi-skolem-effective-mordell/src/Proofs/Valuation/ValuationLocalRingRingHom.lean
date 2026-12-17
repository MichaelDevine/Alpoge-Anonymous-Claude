module
public import Proofs.IntermediateField.IntermediateFieldValuationLinIndep
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def aux_decl_974 (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def subfieldDef_10 (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (aux_decl_974 w '' {x ∈ S | w x ≤ 1})

def AuxNs2046 : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def valuationRingHomNnrealDef_4 : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; AuxNs4021 (w.comap b) w t) ↔
    AlgebraicIndependent (subfieldDef_10 w (Set.range b)) (aux_decl_974 w ∘ t))

def AuxNs5716 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ]
  (c : F →ₐ[aux_sym_7787] Φ) (s : aux_sym_3292) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), ValuationNnrealStruct s (aux_sym_6637 w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (aux_decl_974 w ∘ c ∘ T))) (aux_decl_974 w (c f))

def valuationAlgHomNnrealDef_3 : Prop := AuxNs5178 → AuxNs4333 → ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ] (s : aux_sym_3292)
  (w : Valuation Φ ℝ≥0), valuationAlgHomNnrealDef s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[aux_sym_7787] Ω) (S : Ω), valuationAlgHomNnrealDef s w₀ ∧ aux_sym_6637 w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ valuationRingHomAlgHomDef_2 l w₀ ![S]

def subfieldDef_11 : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6310
