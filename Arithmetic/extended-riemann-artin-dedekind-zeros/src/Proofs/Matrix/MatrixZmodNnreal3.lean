module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def zmodDef_255 : Prop := zmodPrimeDef_20 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ (m + 1))) a, AuxNs2909 (fun ω α => E α ω) →
    nnrealFinsetDef_5 R E 1 a = S.aux_sym_113 (aux_sym_9676 U) (m + 1) E a

def AuxNs3888 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (AuxNs265 p)) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    (∀ α l, (p : AuxNs265 p) ^ (m + 1) ∣ w α l - w' α l) → nnrealFinsetDef_5 R Z w a = nnrealFinsetDef_5 R Z w' a

def AuxNs1119 : Prop := zmodPrimeDef_20 → auxDef_6969 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) (w : Matrix σ A (AuxNs265 p)) a
    (g : aux_sym_4202), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → g • nnrealFinsetDef_5 R Z w a = nnrealFinsetDef_5 R (fun α => aux_decl_574 g (Z α)) w a

def matrixZmodSumDef_3 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs889 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : NnrealStruct S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (AuxNs265 p)) a, AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → AuxNs564 w →
    nnrealFinsetDef_5 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      nnrealFinsetDef_5 R Z (w * L.map (Int.cast : ℤ → AuxNs265 p)) a

end aux_sym_10207.AuxNs2450.AuxNs4129
