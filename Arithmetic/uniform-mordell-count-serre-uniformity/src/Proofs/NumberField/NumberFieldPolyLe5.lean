module
public import Proofs.NumberField.NumberFieldPlacePoly27
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldPolyMatrixEq9

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

private lemma aux_le_lem_15 {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, h_step_14142, -⟩ := aux_lem_6251 G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have h_step_55372 : n + n ≤ G^[1] n := (h_step_14142 0 n n n h0 h0).1
  have h_step_52498 : 2 ^ n ≤ G^[1] n := (h_step_14142 0 n n n h0 h0).2.2.2.1
  have h_step_30231 : 2 ^ n * n ≤ G^[2] n := (h_step_14142 1 n _ _ h_step_52498 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (h_step_14142 2 n _ _ h_step_30231 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (h_step_14142 1 n _ _ h_step_55372 h_step_55372).2.2.2.2.1
  have h_step_45048 : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (h_step_14142 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (h_step_14142 1 n _ _ h1 h_step_55372).2.2.1
  have h_step_2337 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (h_step_14142 4 n _ _ h_step_45048 (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have h_step_19117 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (h_step_14142 5 n _ _ h_step_2337 (h_step_55372.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := h_step_19117
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem aux_lem_7342 : auxDef_10651 := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact ne_zero_of_poly_coeff_lem m (by omega) _ (aux_le_lem_15 hGG' m (by omega)) φ H hsq hH

end AuxNs3019.Integral
