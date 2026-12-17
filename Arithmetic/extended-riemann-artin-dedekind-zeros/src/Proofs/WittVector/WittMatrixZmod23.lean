module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450

def AuxNs1611 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5140 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ =>
  matrixZmodNnrealDef_4 ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : aux_sym_1256.aux_sym_7932 p), α ≠ γ → AuxNs2909 (fun ω α => E α ω) → (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (AuxNs265 p)).updateRow α
      (Pi.single α (1 : AuxNs265 p) + ((p : AuxNs265 p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p)))
      a = ζ E a

def AuxNs3195 : Prop := AuxNs3848 → auxDef_5487 → AuxNs6850 → AuxNs3135 → AuxNs5594 → AuxNs5140 → AuxNs1611 →
  primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (u : σ → AuxNs265 p),
    AuxNs2909 (fun ω α => E α ω) → (∀ α, (p : AuxNs265 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
