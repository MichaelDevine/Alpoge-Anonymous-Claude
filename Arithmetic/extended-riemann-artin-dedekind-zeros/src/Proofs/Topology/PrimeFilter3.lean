module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs3027

theorem aux_lem_1299 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : AuxNs5926 p} (huv : u.aux_decl_141 n v)
    (hvw : v.aux_decl_141 n w) : u.aux_decl_141 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end AuxNs3027

theorem aux_lem_23565 : AuxNs3027 := by
  intro h_step_53029 h_step_11673 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := h_step_11673 p m w hw
  exact (h_step_53029 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (AuxNs3027.aux_lem_1299 huw hc))

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
