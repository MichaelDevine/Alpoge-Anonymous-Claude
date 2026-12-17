import Proofs.WittVector.WittMvpolySubmodule7
import Proofs.WittVector.WittMvpolyMatrix32

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058

def linearMapPrimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittStruct2 p c → ∃ π : ∀ N : ℝ, AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) dep →ₗ[aux_sym_4249.aux_sym_1256.aux_sym_7932 p] aux_sym_5392 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) N,
    AuxNs172 p dep (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) π (prodDef_70 p dep c (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) ∧
      ∀ y : ι → AuxNs265 p, mvpolyLinearMapFinsetDef_4 π (auxDef_253 dep c (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) y) y

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
