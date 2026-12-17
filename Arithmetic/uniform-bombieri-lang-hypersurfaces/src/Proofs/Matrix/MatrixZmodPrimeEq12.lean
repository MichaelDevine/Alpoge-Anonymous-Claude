module
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField11

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open aux_sym_4157 Matrix

namespace AuxNs4609

theorem eq_of_zmod_prime_lem_28 {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    matrixZmodDef_41 (c • w) = matrixZmodDef_41 w := by
  ext a
  simp only [matrixZmodDef_41, Set.mem_ofPred_eq, Matrix.smul_vecMul]
  refine exists_congr fun t => ?_
  rw [smul_comm t c w, smul_right_inj hc]

end AuxNs4609

open AuxNs4609 in
theorem aux_lem_6564 : AuxNs4609 := by
  intro p _ ν hν
  set g : ℕ := Int.gcd (ν 0) (ν 1) with hg
  have h_step_2059 : (g : ℤ) ∣ ν 0 := Int.gcd_dvd_left ..
  have h_step_12839 : (g : ℤ) ∣ ν 1 := Int.gcd_dvd_right ..
  obtain ⟨a, ha⟩ := h_step_2059
  obtain ⟨b, hb⟩ := h_step_12839
  have hg0 : g ≠ 0 := by
    intro h0
    apply hν
    funext i
    fin_cases i <;> simp [ha, hb, h0]
  have h_step_20222 : (g : ℤ) = ν 0 * Int.gcdA (ν 0) (ν 1) + ν 1 * Int.gcdB (ν 0) (ν 1) :=
    Int.gcd_eq_gcd_ab _ _
  have aux_sym_3753 : a * Int.gcdA (ν 0) (ν 1) + b * Int.gcdB (ν 0) (ν 1) = 1 := by
    have h_step_5611 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0
    apply mul_left_cancel₀ h_step_5611
    generalize Int.gcdA (ν 0) (ν 1) = A at h_step_20222 ⊢
    generalize Int.gcdB (ν 0) (ν 1) = B at h_step_20222 ⊢
    rw [ha, hb] at h_step_20222
    linear_combination -h_step_20222
  have aux_sym_7047 : (fun i => (ν i : ZMod p)) = (g : ZMod p) • ![(a : ZMod p), b] := by
    funext i
    fin_cases i <;> simp [ha, hb]
  have hgp : (g : ZMod p) ≠ 0 := by
    intro h0
    apply hν
    rw [aux_sym_7047, h0, zero_smul]
  refine ⟨a, b, -Int.gcdB (ν 0) (ν 1), Int.gcdA (ν 0) (ν 1), by linarith, ?_, ?_, ?_⟩
  · have h0 : a.natAbs ≤ (ν 0).natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    have h1 : b.natAbs ≤ (ν 1).natAbs := by
      rw [hb, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hg0)
    omega
  · intro h0
    apply hν
    rw [aux_sym_7047, h0, smul_zero]
  · rw [aux_sym_7047, eq_of_zmod_prime_lem_28 _ hgp]

end AuxNs3019.AuxNs6114.AuxNs2389
