module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs3981

def linearMapZmodFinsuppDef_2 (p m i : ℕ) : aux_sym_7019 p m ≃ₗ[ZMod (p ^ (m + 1))] aux_sym_7019 p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem aux_eq_lem_9441 (p m i l : ℕ) : linearMapZmodFinsuppDef_2 p m i (aux_sym_253 l) = aux_sym_253 (Equiv.swap 0 i l) := by
  simp [linearMapZmodFinsuppDef_2, aux_sym_253]

theorem aux_mem_lem_720 (p m i : ℕ) : linearMapZmodFinsuppDef_2 p m i ∈ aux_sym_2902 p m := by
  show ∀ᶠ n in atTop, linearMapZmodFinsuppDef_2 p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := aux_eq_lem_9441 p m i n
  simpa [aux_sym_253, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end AuxNs3981

open AuxNs3981 in
theorem aux_lem_8153 : AuxNs3981 := fun p _ m i =>
  ⟨⟨linearMapZmodFinsuppDef_2 p m i, aux_mem_lem_720 p m i⟩, fun l => aux_eq_lem_9441 p m i l⟩

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
