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

def AuxNs6430 : Prop := primeDef_21 fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  AuxNs3684 ξ (1 : Matrix B B (AuxNs265 _)) ∧ ∀ g h : Matrix B B (AuxNs265 _), AuxNs3684 ξ g → AuxNs3684 ξ h → AuxNs3684 ξ (g * h)

def AuxNs3820 : Prop := primeDef_21 fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (AuxNs265 p)), (∀ a b, (p : AuxNs265 p) ^ n ∣ g a b - h a b) → AuxNs3684 ξ g → AuxNs3684 ξ h

def matrixDef_214 : Prop := primeDef_21 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → AuxNs3684 ξ (Matrix.transvection a b (c : AuxNs265 p))

def AuxNs1313 : Prop := primeDef_21 fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (aux_sym_1256.aux_sym_7932 p)ˣ), AuxNs3684 ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))))

def AuxNs2820 : Prop := AuxNs3316 → primeDef_21 fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (AuxNs265 p)), g.det = 1 → AuxNs3684 ξ g) → matrixZmodNnrealDef_4 ξ

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
