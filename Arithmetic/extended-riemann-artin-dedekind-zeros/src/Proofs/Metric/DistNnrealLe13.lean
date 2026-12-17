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

theorem dist_le_of_nnreal_lem_7 {n : X} (hn : n ∈ S.AuxStruct50) {y z : aux_sym_6440 𝔏} (hy : auxDef_1821 y) (hz : auxDef_1821 z)
    (hzb : auxDef_9217 z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.aux_sym_5421 n y m + S.aux_sym_5421 n z m - dist n m ^ 2 / (2 * t) - S.aux_sym_3781 n y (t • z) ≤
      S.aux_sym_5421 n (y ⊞₂ z) m := by
  have h_step_41314 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : auxDef_1821 (y ⊞₂ z) := by
    unfold auxDef_1821 at *
    rw [aux_sym_6440.aux_eq_lem_2289, hy, hz, add_zero]
  have h_step_16013 : auxDef_1821 (t • z) := of_nnreal_lem_359 hz t
  have h_step_13948 : n ∈ S.Z := S.fld_853 hn
  have h_step_50881 : S.R n (t • z) ∈ S.Z := S.fld_336 n hn _ h_step_16013
  have h2 := S.fld_824 n hn (y ⊞₂ z) (t • z) hs h_step_16013
  rw [aux_sym_10020.eq_of_nnreal_lem_359] at h2
  have h3 := S.cmp n hn m hm (t • z) h_step_16013
  rw [S.aux_sym_1544 m hm t z hz, S.aux_sym_1544 n h_step_13948 t z hz, aux_sym_10020.aux_eq_lem_14871, dist_comm m n] at h3
  have h4 := S.aux_sym_2541 m hm (S.R n (t • z)) h_step_50881 y (y ⊞₂ z) hy hs
  rw [aux_sym_10020.dist_eq_lem_127] at h4
  have h_step_6129 := le_trans (le_abs_self _) h4
  have aux_sym_10106 : aux_sym_6129 (y ⊞₂ z) z = aux_sym_2804 z ^ 2 + aux_sym_6129 y z := by
    have e1 := aux_sym_10020.dist_lem z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = aux_sym_2804 y := by
      rw [aux_sym_10020.aux_sym_7494]
      exact aux_sym_10020.dist_eq_lem_127 z y
    have aux_sym_7858 := aux_sym_10020.aux_eq_lem_15214 y z
    rw [e2] at e1
    rw [aux_sym_10020.aux_sym_876 (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have h_step_32240 : aux_sym_2804 z * D ≤ D ^ 2 / (2 * t) + t * aux_sym_2804 z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * aux_sym_2804 z ^ 2 / 2 - aux_sym_2804 z * D = (D - t * aux_sym_2804 z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * aux_sym_2804 z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * aux_sym_2804 z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * aux_sym_2804 z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * aux_sym_2804 z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * aux_sym_2804 z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h_step_34256 : (t : ℝ) * aux_sym_6129 (y ⊞₂ z) z = t * aux_sym_2804 z ^ 2 + t * aux_sym_6129 y z := by
    rw [aux_sym_10106]
    ring
  unfold aux_sym_5421 aux_sym_3781 aux_sym_5421
  rw [aux_sym_10020.eq_of_nnreal_lem_359]
  linarith

end AuxNs6320

end aux_sym_10207.AuxNs1824
