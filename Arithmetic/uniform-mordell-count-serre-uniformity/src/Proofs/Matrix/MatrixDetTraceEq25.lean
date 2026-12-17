import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

namespace AuxNs3019.AuxNs6114

open Matrix
open scoped MatrixGroups Classical

namespace AuxNs5452

variable {p : ℕ}

theorem matrix_det_eq_of_trace_lem_3 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (aux_sym_5952 : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [Matrix.trace_fin_two] at aux_sym_5952
  have hd : J 1 1 = -J 0 0 := by linear_combination aux_sym_5952
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, hd] <;> ring

theorem ne_of_matrix_zmod_lem [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : AuxNs6298 J)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) (x : ZMod p) : a ᵥ* J ≠ x • a := by
  intro h
  have h2 : a ᵥ* (J * J) = (x ^ 2) • a := by
    rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
  rw [matrix_det_eq_of_trace_lem_3 J aux_sym_5952.1, Matrix.vecMul_smul, Matrix.vecMul_one] at h2
  have h3 : (x ^ 2 + J.det) • a = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  exact aux_sym_5952.2 x ((smul_eq_zero.mp h3).resolve_right ha)

theorem eq_zero_of_zmod_lem_35 {M : Type*} [AddCommGroup M] (e : (Fin 2 → ZMod p) →+ M)
    (a : Fin 2 → ZMod p) : p • e a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    ext i
    simp
  rw [this, map_zero]

abbrev zmodDef_207 : Fin 2 → ZMod p := ![1, 0]

def aux_sym_1799 : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem matrix_zmod_eq_lem_33 :
    ((aux_sym_1799 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ (zmodDef_207 : Fin 2 → ZMod p) = zmodDef_207 := by
  ext i
  fin_cases i <;> simp [aux_sym_1799, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem eq_zero_of_matrix_zmod_lem_6 [Fact p.Prime] (hp : 5 ≤ p) (w : Fin 2 → ZMod p) (s : ℤˣ)
    (h : ((aux_sym_1799 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = (s : ℤ) • w) : w 1 = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [aux_sym_1799, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h0
  · have two : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    simp at h1
    have : (2 : ZMod p) * w 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left two

theorem eq_of_zmod_lem_294 [NeZero p] (w : Fin 2 → ZMod p) (h : w 1 = 0) : w = (w 0).val • zmodDef_207 := by
  ext i
  fin_cases i <;> simp [h]

end AuxNs5452

open AuxNs5452 in
theorem aux_lem_19623 : AuxNs3019.AuxNs6114.AuxNs5452 := by
  intro F _ _ W p hp aux_sym_8215 hN hB
  have := Fact.mk hp
  obtain ⟨e, J, ⟨he, h_step_14050⟩, aux_sym_5952, hcomm⟩ := hN
  obtain ⟨e', ⟨aux_sym_7719, h_step_50771⟩, h_step_34892⟩ := hB
  obtain ⟨σ, hσ⟩ := h_step_34892 aux_sym_1799
  obtain ⟨s, hs⟩ := hcomm σ
  obtain ⟨a, ha⟩ := h_step_14050 (e' zmodDef_207) (eq_zero_of_zmod_lem_35 (M := AuxNs3019.auxDef_4766 W) e' _)
  have hfix : AuxNs3019.aux_sym_5431 W σ (e a) = e a := by
    rw [ha, hσ, matrix_zmod_eq_lem_33]
  obtain ⟨w, hw⟩ := h_step_50771 (e (a ᵥ* J)) (eq_zero_of_zmod_lem_35 (M := AuxNs3019.auxDef_4766 W) e _)
  have hQ := hs a a hfix
  rw [← hw, hσ, ← map_zsmul] at hQ
  have hw1 := eq_zero_of_matrix_zmod_lem_6 aux_sym_8215 w s (aux_sym_7719 hQ)
  rw [eq_of_zmod_lem_294 w hw1, map_nsmul, ← ha, ← map_nsmul] at hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    have := aux_sym_7719 (ha.symm.trans (map_zero e').symm)
    simpa using congrFun this 0
  apply ne_of_matrix_zmod_lem aux_sym_5952 ha0 (w 0)
  rw [← he hw, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

end AuxNs3019.AuxNs6114
