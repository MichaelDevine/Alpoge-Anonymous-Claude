module

public import Proofs.WittVector.WittMatrixDet32
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

def auxDef_5487 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → matrixZmodDef_28 ξ ∧ matrixZmodNnrealDef_3 ξ

def AuxNs3135 : Prop := AuxNs3848 → primeDef_21 fun _ ξ κ => matrixZmodNnrealDef_4 ξ → matrixZmodSumDef ξ κ

def AuxNs6850 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → matrixZmodDef_26 ξ

def AuxNs4754 : Prop := AuxNs3848 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → AuxNs4004 ξ

def AuxNs5594 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (AuxNs265 p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)),
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ξ Z (M * w) a = ξ Z w a

def AuxNs5140 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ),
    AuxNs2909 (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p)) a = ζ E a

def matrixZmodDef_32 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (u : σ → AuxNs265 p),
    AuxNs2909 (fun ω α => E α ω) → (∀ α, (p : AuxNs265 p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def AuxNs3209 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5140 → matrixZmodDef_32 →
  primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → zmodDef_271 ξ

def AuxNs5759 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ _ => matrixZmodNnrealDef_4 ξ → zmodDef_271 ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : AuxNs265 p), α ≠ γ →
    AuxNs2909 (fun ω α => E α ω) → (∀ m, aux_sym_5807 (fun j => a (α, j)) (m + i) ≤ aux_sym_5807 (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (AuxNs265 p)).updateRow α (Pi.single α (1 : AuxNs265 p) + ((p : AuxNs265 p) ^ i * χ) • (Pi.single γ (1 : AuxNs265 p) : σ → AuxNs265 p))) a = ζ E a

def AuxNs3212 : Prop := AuxNs3848 → AuxNs5594 → AuxNs5759 → primeDef_21 fun _ ξ _ => matrixZmodNnrealDef_4 ξ → zmodDef_271 ξ →
  AuxNs4626 ξ

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
