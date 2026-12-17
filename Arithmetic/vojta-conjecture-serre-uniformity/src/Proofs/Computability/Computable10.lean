import Proofs.NumberField.NumberFieldMvpolyPoly25
import Proofs.WittVector.WittMvpolyMatrix33

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

def auxDef_2527 (B : ℕ → ℕ) : ℕ → ℕ := auxDef_1681 (E.aux_sym_3576 (E.aux_decl_628 B))

def auxDef_10060 (B : ℕ → ℕ) (q n : ℕ) : ℕ := auxDef_3758 B (auxDef_10092 q) (auxDef_9730 q) (auxDef_9187 q) q n

def auxDef_23 (B : ℕ → ℕ) (n : ℕ) : ℕ := auxDef_10060 (auxDef_2527 B) 3 (n + 1)

def AuxNs4009 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * auxDef_23 B n * (auxDef_23 B n).factorial

end aux_sym_5167.aux_sym_10058.AuxNs781
