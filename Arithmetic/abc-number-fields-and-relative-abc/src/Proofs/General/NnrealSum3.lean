import Proofs.Metric.ZmodDistLogDefs3
import Proofs.Metric.ZmodDistNnreal9
import Proofs.General.LogEnnrealNnreal3
import Proofs.Topology.ZmodPrimeTendsto3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

def aux_sym_387 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263) : τ → auxDef_263 :=
  fun β ω => φ (fun α => Z α ω) β
def aux_sym_7135 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def AuxNs163 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end aux_sym_5167.E.AuxStruct286
