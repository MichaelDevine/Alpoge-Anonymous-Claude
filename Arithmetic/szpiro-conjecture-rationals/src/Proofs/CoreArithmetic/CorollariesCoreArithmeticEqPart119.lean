module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2
public import Proofs.MatrixLinear.CorollariesMatrix462

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem core_arithmetic_eq_lem_1942 : IsAbelianHeightsEqPred560 := by
  intro C hC h_step_hyp_44890 h_step_hyp_33030 W L M f a hΔ hL hM h_mem_hyp_4378 h_eq_hyp_4968
  obtain ⟨m, hm1, h_le_hyp_2342, hm⟩ := h_step_hyp_44890 W M f a hM h_mem_hyp_4378 h_eq_hyp_4968
  have hconst := (h_step_hyp_33030 M f a hM h_eq_hyp_4968).2.2.1
  obtain ⟨t, core_arithmetic_eq_lem_1284, h_step_hyp_23630, ht⟩ := MatrixLinearNs2370.matrix_linear_mem_lem_2492 (abelianHeightsDef_800 a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl h_mem_hyp_4378 h_eq_hyp_4968 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_hyp_2342
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end Corollaries
