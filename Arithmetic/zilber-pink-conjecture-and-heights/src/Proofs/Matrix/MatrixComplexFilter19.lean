import Proofs.Matrix.MatrixComplexDeriv20
import Proofs.Matrix.MatrixComplexFilterEq4
import Proofs.Matrix.MatrixComplexFilterMem3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
variable {D : AuxStruct54}

theorem aux_sym_376 (cn : aux_sym_10665.auxDef_10560) : auxDef_11178 := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, aux_sym_5432, hE⟩ := norm_eq_zero_lem_3 (D := D)
  obtain ⟨B, aux_sym_9577, hB⟩ := norm_le_lem_239 a
  have aux_sym_3044 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (aux_sym_3044 _ aux_sym_10665.P.aux_sym_4150)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have aux_sym_2778 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) aux_sym_2778) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', aux_sym_5026, ra', e, hg⟩ := aux_eq_lem_9659 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [aux_sym_10576.aux_eq_lem_13733 ra'.1.2 e']
    exact aux_lem_12954 e (by rw [aux_sym_10665.Y.aux_eq_lem_15097, ← map_pow, pow_three', (a.aux_sym_1126 j j j).2, map_zero])
  have h_step_16821 : ad D.L ℂ (aux_sym_135 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [complex_eq_lem_106]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (aux_decl_466 aux_sym_3044 h_step_16821 z (aux_sym_8326 a t0 (a.aux_sym_1588.2 hx) aux_sym_5026 ra' e' (by rw [hg]; exact ht) j)) aux_sym_5432.le)
  obtain ⟨i, hi⟩ := aux_lem_4007 γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (aux_sym_6450 (aux_lem_1278 hγ) aux_sym_5026) i j).1
  have e1 : (aux_sym_7426 ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 γ).2, one_mulVec]
  rw [e1] at r
  have k := aux_le_lem_10202 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have aux_sym_5555 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at aux_sym_5555
  linarith

end aux_sym_6671.Z.aux_sym_4567
