import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.General.LogLe26

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs5494.AuxNs535 AuxNs4814

namespace AuxNs1245

variable {P a k : ℕ}

theorem aux_le_lem_2298 (hP : 1 ≤ P) {y t : ℕ} (ha : a ≤ P ^ aux_sym_8097 1 y) (hk : k ≤ aux_sym_8097 1 t) :
    a ^ k ≤ P ^ aux_sym_8097 1 (y + t) :=
  (aux_le_lem_183 ha k).trans (Nat.pow_le_pow_right hP ((Nat.mul_le_mul_left _ hk).trans_eq (pow_add 2 y t).symm))

theorem aux_le_lem_10198 (g : ℕ) : 10 ^ 15 ≤ aux_sym_4185 g 5 ∧ g + 1 ≤ aux_sym_4185 g 5 ∧ aux_sym_4185 g 3 ≤ aux_sym_4185 g 5 ∧ aux_sym_4185 g 4 ≤ aux_sym_4185 g 5 := by
  unfold aux_sym_4185
  refine ⟨?_, le_trans (by omega) (Nat.le_self_pow (by norm_num) _), Nat.pow_le_pow_right (by omega) (by norm_num),
    Nat.pow_le_pow_right (by omega) (by norm_num)⟩
  calc 10 ^ 15 = 1000 ^ 5 := by norm_num
    _ ≤ (1000 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5

theorem aux_le_lem_10505 (g j : ℕ) : 2 ^ auxDef_6723 g j ≤ (j + 2) ^ aux_sym_8097 1 (aux_sym_4185 g 5 + 2) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 1 := Nat.pow_log_le_self 2 (by omega)
  have aux_sym_7560 : 2 ^ (Nat.log 2 (j + 1) + 1) ≤ (j + 2) ^ 2 := by
    rw [pow_succ]
    nlinarith
  rw [auxDef_6723, pow_add]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ j + 2 by omega) _) aux_sym_7560).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  change 2 ^ aux_sym_4185 g 5 + 2 ≤ 2 ^ (aux_sym_4185 g 5 + 2)
  have h1 := Nat.one_le_two_pow (n := aux_sym_4185 g 5)
  have e : 2 ^ (aux_sym_4185 g 5 + 2) = 2 ^ aux_sym_4185 g 5 * 4 := by rw [pow_add]; norm_num
  omega

end AuxNs1245

open AuxNs1245 in
theorem aux_lem_13980 : AuxNs2703.AuxNs1245 := by
  intro hF g j
  obtain ⟨h_step_8262, hg, h3, h4⟩ := aux_le_lem_10198 g
  have hP : 2 ≤ j + 2 := by omega
  have hB := aux_le_lem_10505 g j
  have hG := (hF 0).2.1 9 (2 ^ auxDef_6723 g j)
  have hE : (0 + 11) ^ (2 * 9) ≤ aux_sym_8097 1 64 := by
    change _ ≤ 2 ^ 64
    norm_num
  have e2 : 2 * 10 ^ 15 * (g + 1) ^ 5 = 2 * aux_sym_4185 g 5 := by
    unfold aux_sym_4185
    ring
  rw [auxDef_10831, auxDef_7953, e2, auxDef_5015]
  generalize 2 ^ auxDef_6723 g j = B at hB hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (AuxNs391.aux_sym_6031 0)^[9] B = F at hG ⊢
  generalize aux_sym_4185 g 3 = aux_sym_10146 at h3 ⊢
  generalize aux_sym_4185 g 4 = aux_sym_10046 at h4 ⊢
  generalize aux_sym_4185 g 5 = W at h_step_8262 hg h3 h4 hB ⊢
  have hT : ∀ {c : ℕ}, c ≤ W → c ≤ (j + 2) ^ aux_sym_8097 1 W := fun h => aux_le_lem_8099 hP (aux_le_lem_8338 h)
  have aux_sym_4620 : 2 ≤ W := by linarith
  have h1 : 0 + B + 2 ≤ (j + 2) ^ aux_sym_8097 1 (W + 3) := by
    rw [Nat.zero_add]
    exact aux_le_lem_6593 (h := 0) hP hB (hT aux_sym_4620) (by omega) (by omega)
  have h2 : F ≤ (j + 2) ^ aux_sym_8097 1 (W + 3 + 64) := hG.trans (aux_le_lem_2298 (by omega) h1 hE)
  have h_step_54981 : B * F ≤ (j + 2) ^ aux_sym_8097 1 (W + 68) := aux_le_lem_6768 (h := 0) hP hB h2 (by omega) (by omega)
  have h_step_6129 : 1 + B * F ≤ (j + 2) ^ aux_sym_8097 1 (W + 69) :=
    aux_le_lem_6593 (h := 0) hP (hT (by omega)) h_step_54981 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (j + 2) ^ aux_sym_8097 1 (W + 70) := aux_le_lem_6768 (h := 0) hP hB h_step_6129 (by omega) (by omega)
  have aux_sym_10106 : g + B * (1 + B * F) ≤ (j + 2) ^ aux_sym_8097 1 (W + 71) :=
    aux_le_lem_6593 (h := 0) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (j + 2) ^ aux_sym_8097 1 (W + 72) :=
    aux_le_lem_6593 (h := 0) hP aux_sym_10106 (hT (by omega)) (by omega) (by omega)
  have h_step_21241 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ aux_sym_8097 1 (W + 72 + 3) :=
    aux_le_lem_2298 (by omega) h7 (by change 5 ≤ 2 ^ 3; norm_num)
  have hA : 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 ≤ (j + 2) ^ aux_sym_8097 1 (W + 76) :=
    aux_le_lem_6768 (h := 0) hP (hT h_step_8262) h_step_21241 (by omega) (by omega)
  generalize 10 ^ 15 * (g + B * (1 + B * F) + 1) ^ 5 = A at hA ⊢
  have h_step_8279 : 2 ^ aux_sym_10046 ≤ (j + 2) ^ aux_sym_8097 1 W := aux_le_lem_348 hP (aux_le_lem_8338 h4)
  have hM : aux_sym_10146 + 2 ^ aux_sym_10046 + 1 + 1 ≤ (j + 2) ^ aux_sym_8097 1 (W + 3) :=
    aux_le_lem_6593 (h := 0) (z := W + 3) hP
      (aux_le_lem_6593 (h := 0) (z := W + 2) hP (aux_le_lem_6593 (h := 0) (z := W + 1) hP (hT h3) h_step_8279
        (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)) (hT (by omega)) (by omega) (by omega)
  have hs : A + (aux_sym_10146 + 2 ^ aux_sym_10046 + 1 + 1) + 1 ≤ (j + 2) ^ aux_sym_8097 1 (W + 78) :=
    aux_le_lem_6593 (h := 0) hP (aux_le_lem_6593 (h := 0) (z := W + 77) hP hA hM (by omega) (by omega))
      (hT (by omega)) (by omega) (by omega)
  have h_step_698 : aux_sym_8097 1 (W + 78) ≤ 2 ^ (2 * W) := Nat.pow_le_pow_right (n := 2) (by norm_num) (show W + 78 ≤ 2 * W by linarith)
  have aux_sym_755 : aux_sym_8097 4 aux_sym_10046 = aux_sym_8097 3 (2 ^ aux_sym_10046) := (aux_eq_lem_6912 1 aux_sym_10046 3).symm
  calc aux_sym_8097 3 A + (aux_sym_8097 3 aux_sym_10146 + aux_sym_8097 4 aux_sym_10046 + 1) ≤ aux_sym_8097 3 A + aux_sym_8097 3 (aux_sym_10146 + 2 ^ aux_sym_10046 + 1 + 1) := by
        rw [aux_sym_755]
        exact Nat.add_le_add_left (aux_le_lem_7339 (aux_le_lem_814 2 aux_sym_10146 (2 ^ aux_sym_10046)) le_rfl) _
    _ ≤ aux_sym_8097 3 (A + (aux_sym_10146 + 2 ^ aux_sym_10046 + 1 + 1) + 1) := aux_le_lem_814 2 _ _
    _ ≤ _ := aux_le_lem_1455 3 (hs.trans (Nat.pow_le_pow_right (by omega) h_step_698))

end aux_sym_5167.AuxNs2703
