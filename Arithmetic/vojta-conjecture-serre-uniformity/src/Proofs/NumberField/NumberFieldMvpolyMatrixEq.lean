import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial NumberField Module Matrix Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303
open Fintype (card)

private theorem aux_eq_lem_3525 (a β : ℕ) :
    auxDef_6511 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [auxDef_6511, auxDef_4738, aux_sym_3113, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem aux_le_lem_2869 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem aux_le_lem_5686 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ auxDef_6511 a β := by
  refine (aux_le_lem_2869 a β).trans ?_
  rw [aux_eq_lem_3525]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem aux_le_lem_1459 (A L : ℕ) (hL : 0 < L) : L + aux_sym_4185 A 1 + aux_sym_4185 A 1 ≤ aux_sym_4185 A 9 * L := by
  unfold aux_sym_4185
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have h_step_21241 : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h_step_256 : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h_step_256]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl h_step_21241
  nlinarith

private theorem aux_lem_18007 (hR : derivationMvpolyLogDef) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.aux_decl_607 (auxDef_6511 a β) X L (depth a β * L) J) :
    𝒢.aux_decl_607 (auxDef_6511 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1)
      (aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) * (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1)) J := by
  have ⟨hs, h_step_42221, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (auxDef_6511 a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) * (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1)
      ≤ aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) * (aux_sym_4185 (auxDef_6511 a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (aux_le_lem_1459 _ L hL)
    _ = aux_sym_4185 (auxDef_6511 a β) 9 * aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β) * L := by ring

theorem aux_lem_5351 : linIndepExpDef := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD aux_sym_4697 h_step_8352
  have hk := aux_le_lem_5686 a β
  have aux_sym_6142 : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (auxDef_6511 a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 1) J (Fin N) f₀ hs aux_sym_6142 hk (aux_lem_18007 hR 𝒢 a β X L J hD)
    aux_sym_4697 h_step_8352
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
