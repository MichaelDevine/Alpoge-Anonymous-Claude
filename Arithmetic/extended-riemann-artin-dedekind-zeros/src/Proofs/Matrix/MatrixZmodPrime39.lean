module

public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs2258 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) [W.IsDense] (D : AuxNs413 W) (S : aux_sym_10109 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ aux_decl_165 p → AuxNs149 p (aux_sym_9676 U) lam →
    S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l) =
        S.co (aux_sym_9676 U) lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) ⊞₂ lam • aux_sym_1256.finsetDef_215 W {aux_sym_6593 p m ι l} ∧
      aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι l} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l))

def matrixZmodPrimeDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n)
  (ξ : matrixZmodNnrealDef_2 W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (l : A) (N : AuxNs5727 W.M) (h : aux_sym_4202),
    AuxNs2909 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => aux_decl_574 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (AuxNs265 p)) a, AuxNs564 w →
      h • ξ Z w a = ξ (fun α => aux_decl_574 h (Z α)) w a) →
    matrixZmodDef_40 ζ ξ Z l N → matrixZmodDef_40 ζ ξ (fun α => aux_decl_574 h (Z α)) l (AuxNs5727.map (W.fld_1840 h) N)

end aux_sym_10207.AuxNs2450.AuxNs4129
