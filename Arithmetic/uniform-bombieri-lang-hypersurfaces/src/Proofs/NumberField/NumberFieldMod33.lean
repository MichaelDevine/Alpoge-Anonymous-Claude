import Proofs.General.AuxLemmas1004
import Proofs.General.AuxLemmas1037
import Proofs.General.AuxLemmas1016
import Proofs.Matrix.MatrixDetTraceLe7
import Proofs.Matrix.MatrixDetZmodEq8

namespace aux_sym_5167.AuxNs404.AuxNs248

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs273 AuxNs3019.AuxNs4284 AuxNs3019.AuxNs6114 Module NumberField

theorem aux_lem_11312 : zmodPrimeDef_16 :=
  aux_lem_4188 aux_lem_13880 aux_lem_33497 aux_lem_26786.1 aux_lem_26786.2.1 aux_lem_26786.2.2.2.2.2
    aux_lem_18662 aux_lem_32085 aux_lem_14070 aux_lem_30813
    aux_lem_26786.2.2.1

theorem aux_lem_636 : weierstrassNumberFieldFinrankDef_5 (10 ^ 700) 120 :=
  (aux_lem_18001 aux_lem_12242 aux_lem_8709 aux_lem_4624
    AuxNs4284.aux_lem_31418 aux_lem_18011 aux_lem_24176).2

def auxDef_13205 (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def auxDef_8252 (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + auxDef_13205 d ^ 600

theorem aux_mono_lem_121 : Monotone auxDef_13205 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem aux_le_lem_3245 (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ auxDef_13205 d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ auxDef_13205 d := aux_le_lem_7735 (by omega)

theorem aux_lem_26808 (h0 : auxDef_2110) (h1 : numberFieldFinrankLogDef_16) (h2 : weierstrassNumberFieldPrimeDef_3)
    (h3 : auxDef_3470) (h4 : matrixDetTraceDef) (h5 : auxDef_7911) (aux_sym_10106 : weierstrassNumberFieldMatrixDef_3)
    (h7 : galoisNumberFieldRingHomDef_6) (h_step_21241 : auxDef_11460) (B : ℕ → ℕ) (hB : weierstrassNumberFieldFinrankDef_71 B) :
    weierstrassNumberFieldFinrankDef_38 (auxDef_8252 B) :=
  h2 (h0 aux_lem_4624 aux_lem_9590 aux_lem_18011 aux_lem_24176)
    h1 (h_step_21241 h5 h7 aux_sym_10106 h4 (h3 aux_lem_11312)) aux_lem_9473
    (aux_lem_31371 aux_lem_27228) aux_lem_636
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := aux_lem_19623 F W p hp h5 hN
      ⟨hs, by simpa [auxDef_6670] using aux_lem_1626 F W p hΔ hp (by omega) hs⟩)
    auxDef_13205 B aux_mono_lem_121 (fun d => ⟨aux_le_lem_3245 d, aux_lem_6027 d⟩) hB

theorem aux_lem_16914 {B : ℕ → ℕ} (h : weierstrassNumberFieldFinrankDef_38 B) :
    weierstrassNumberFieldFinrankDef_56 fun d _ => B d + 20 := fun F _ _ W p hΔ h_step_35176 hp hB hD =>
  aux_lem_4414 F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ h_step_35176 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end aux_sym_5167.AuxNs404.AuxNs248
