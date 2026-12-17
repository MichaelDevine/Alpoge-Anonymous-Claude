module

public import Proofs.Convex.ConvexDistNnreal

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

namespace AuxNs6320

variable (S : AuxNs6320 𝔏 X)

theorem dist_le_lem_348 {n : X} (hn : n ∈ S.AuxStruct50) {y z : aux_sym_6440 𝔏} (hy : auxDef_1821 y) (hz : auxDef_1821 z)
    (hzb : auxDef_9217 z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.aux_sym_3781 n y z := by
  set s := y ⊞₂ z with h_step_18713
  have aux_sym_9897 : auxDef_1821 s := by
    have h1 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (1 : ℝ) : aux_sym_6440 𝔏) y z
    have h2 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (-1 : ℝ) : aux_sym_6440 𝔏) y z
    simp only [aux_sym_6440.aux_eq_lem_2372] at h1 h2
    unfold auxDef_1821 at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.AuxStruct50 := S.fld_2907 n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.fld_336 n hn s aux_sym_9897
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have h_step_10213 := S.dist_fld_7 n hn s z aux_sym_9897 hz
  have aux_sym_2965 : dist s z = aux_sym_2804 y := by
    rw [h_step_18713, aux_sym_10020.aux_sym_7494, dist_comm]
    exact aux_sym_10020.dist_eq_lem_127 z y
  have aux_sym_3988 : dist y s = aux_sym_2804 z := by
    rw [h_step_18713]
    exact aux_sym_10020.dist_eq_lem_127 y z
  have h_step_25814 := S.fld_824 n hn y s hy aux_sym_9897
  have hsq := aux_sym_10020.dist_lem y s
  have hnb : aux_sym_2804 s ^ 2 = aux_sym_2804 y ^ 2 + aux_sym_2804 z ^ 2 + 2 * aux_sym_6129 y z := aux_sym_10020.aux_eq_lem_15214 y z
  have h_step_2260 : dist (S.R n s) (S.R n z) ^ 2 ≤ aux_sym_2804 y ^ 2 := by
    rw [← aux_sym_2965]
    gcongr
  rw [aux_sym_3988] at hsq
  unfold aux_sym_3781 aux_sym_5421
  linarith

end AuxNs6320

end aux_sym_10207.AuxNs1824
