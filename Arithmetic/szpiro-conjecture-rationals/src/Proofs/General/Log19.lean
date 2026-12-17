module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Submodule.SubmoduleSubgroupComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem aux_lem_2657 : auxDef_6515 := by
  intro C hC h_step_39633 h_step_29113 W L M f a hΔ hL hM h_step_56114 h_step_28780
  obtain ⟨m, hm1, h_step_8623, hm⟩ := h_step_39633 W M f a hM h_step_56114 h_step_28780
  have hconst := (h_step_29113 M f a hM h_step_28780).2.2.1
  obtain ⟨t, aux_sym_799, h_step_20935, ht⟩ := AuxNs5680.complex_le_lem_52 (aux_sym_10246 a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl h_step_56114 h_step_28780 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_step_8623
    have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end AuxNs3019
