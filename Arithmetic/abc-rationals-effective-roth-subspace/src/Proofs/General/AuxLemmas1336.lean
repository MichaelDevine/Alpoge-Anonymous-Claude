import Proofs.Topology.PrimeFilterLogDefs

noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

def auxDef_9443 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs3457 d n),
  ((aux_sym_7722 W.fld_506 W.scale : ℕ) : ℝ) ^ 2 / 3 ≤ aux_sym_10288 W.scale W.logFinsetDef_4 ∧
  aux_sym_10288 W.scale W.logFinsetDef_4 ≤ AuxNs4096.finsetSumDef_40 (aux_sym_36 W.scale) W.logFinsetDef_4 ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.scale) W.logFinsetDef_4 ≤ (1 + 3 / W.logDef_146 ^ 2) * aux_sym_10288 W.scale W.logFinsetDef_4 ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.scale) W.logFinsetDef_4 ≤
    2 / 5 * ((aux_sym_7722 W.fld_506 W.scale : ℕ) : ℝ) ^ 2

private theorem aux_le_lem_7553 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1 / 400) :
    (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  nlinarith [mul_nonneg h₀ h₀, mul_nonneg (mul_nonneg h₀ h₀) h₀]

theorem aux_lem_14258 : auxDef_9443 := by
  intro A d n W
  have ht : (20 : ℝ) ≤ W.logDef_146 := by
    have := W.aux_sym_9646.fld_2889.2.1
    exact le_of_add_le_of_nonneg_right this (by positivity)
  have hb : W.fld_506 ≠ 0 := by have := W.aux_sym_9646.fld_1177; omega
  set t := W.logDef_146
  set L := t ^ W.fld_506
  set η := aux_sym_36 W.scale
  set lam := ((aux_sym_7722 W.fld_506 W.scale : ℕ) : ℝ)
  have hη : η = (t ^ 2)⁻¹ := inv_pow _ _
  have aux_sym_6897 : 0 < η := by rw [hη]; positivity
  have hη₁ : η ≤ 1 / 400 := by
    rw [hη, one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have hL : 20 ≤ L := ht.trans (le_self_pow₀ (by linarith) hb)
  have hs := sum_le_lem_276 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    aux_sym_6897 (by linarith) (by linarith)
  have hmem := aux_le_lem_2175 (θ := 1 / 2) (η := η) (L := L) (by norm_num) (by norm_num)
    aux_sym_6897 (by linarith) (by linarith)
  have hX := AuxNs4096.AuxNs3623.sum_le_lem_170 (Λ := W.logFinsetDef_4) aux_sym_6897 (by linarith)
    fun l hl => by linarith [(hmem l hl).1]
  change |aux_sym_10288 W.scale W.logFinsetDef_4 - _| ≤ _ at hs
  change aux_sym_10288 W.scale W.logFinsetDef_4 ≤ _ ∧ _ ≤ (1 + η) ^ 2 * aux_sym_10288 W.scale W.logFinsetDef_4 at hX
  set K := aux_sym_10288 W.scale W.logFinsetDef_4
  set X := AuxNs4096.finsetSumDef_40 η W.logFinsetDef_4
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  have h_step_3862 : L ≤ lam := aux_le_lem_9632
  have h_step_38008 : lam < L + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ L by linarith)
  have h_step_44797 : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hK : lam ^ 2 / 3 ≤ K := by nlinarith
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ lam ^ 2 / 3).trans hK
  have hsq : (1 + η) ^ 2 ≤ 1 + 3 / t ^ 2 := by rw [div_eq_mul_inv, ← hη]; nlinarith
  refine ⟨hK, hX.1, hX.2.trans (mul_le_mul_of_nonneg_right hsq hK₀), hX.2.trans ?_⟩
  have h_step_12967 : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  calc (1 + η) ^ 2 * K ≤ (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_12967 (sq_nonneg _)
    _ ≤ 2 / 5 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (aux_le_lem_7553 aux_sym_6897.le hη₁) (sq_nonneg _)
    _ ≤ 2 / 5 * lam ^ 2 := by gcongr

end aux_sym_4781
