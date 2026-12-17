module

public import Proofs.Matrix.MatrixZmodPrime37
public import Proofs.Topology.PrimeTendstoEventuallyLe3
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

namespace AuxNs3770

theorem aux_eq_lem_8772 {Γ : Type} (a b : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 (a * b) Z = aux_decl_574 a (aux_decl_574 b Z) := by
  rfl

theorem aux_eq_lem_7773 {Γ : Type} (a : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 a⁻¹ (aux_decl_574 a Z) = Z := by
  rw [← aux_eq_lem_8772, inv_mul_cancel]
  rfl

end AuxNs3770

open AuxNs3770 in
theorem aux_lem_19132 : AuxNs3770 := by
  intro h_step_36402 p _ _ W _ D S U lam m hU hUI h_step_6258 R h h' g v j aux_sym_10642 hvu hj hg0 hgh h_step_55918
  have key := h_step_36402 aux_lem_12912 p W D S U lam m hU hUI h_step_6258 (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val aux_sym_10642 hvu hj hg0 hgh (fun l hl => by rw [aux_eq_lem_8772, h_step_55918 l hl, aux_eq_lem_7773])
  rw [← key, smul_smul, mul_inv_cancel_left]

end aux_sym_10207.AuxNs2450.AuxNs4129
