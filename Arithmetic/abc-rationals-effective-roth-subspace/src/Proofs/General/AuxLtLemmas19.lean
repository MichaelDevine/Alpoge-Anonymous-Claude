import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13

section

noncomputable section

namespace aux_sym_4781.AuxNs2318


private theorem aux_lt_lem_370 {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem aux_lem_19716 (d r s l m κ : ℕ) :
    aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ =
      d * (100 * (r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1))) + 100 * (r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d +
          1))) := by
  rw [aux_sym_5167.aux_sym_349.aux_sym_5822]; ring

private theorem aux_le_lem_10073 (r s l m : ℕ) :
    auxDef_6229 r s l m ≤ 36 * (r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1))) :=
  calc auxDef_6229 r s l m = 36 * (r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s))) :=
      by rw [auxDef_6229]; ring
    _ ≤ 36 * (r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem aux_le_lem_7309 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ∧ κ < aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ ∧ auxDef_6229 r s l m ≤
        aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ := by
  have hG := aux_lt_lem_370 κ hd
  have aux_sym_4352 : r ^ 2 ≤ r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := aux_lem_19716 d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1))) + 100 * (r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1)))
        hd
  have hK := aux_le_lem_10073 r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem aux_le_lem_10176 (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (auxDef_6229 r s l m + 2 * auxDef_9942 r s l m + (r + 1) * δ) ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : auxDef_9942 r s l m ≤ r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1)) :=
    calc auxDef_9942 r s l m ≤ aux_sym_5167.aux_sym_349.aux_sym_4230 m * (r * (l + s + 1)) := by
          rw [auxDef_9942]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1)) := by gcongr
  have h_step_2080 : (r + 1) * δ ≤ 2 * (r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (aux_lt_lem_370 κ hd).le)
      _ = 2 * (r ^ 4 * aux_sym_5167.aux_sym_349.aux_sym_4202 d κ (d + 1)) := by ring
  have hK := aux_le_lem_10073 r s l m
  rw [aux_lem_19716, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem aux_le_lem_4230 (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (auxDef_6229 r s l m + aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))) ≤ aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m
        κ := by
  have hT : aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1)) ≤ r ^ 4 * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := aux_le_lem_10073 r s l m
  rw [aux_lem_19716]
  exact Nat.mul_le_mul_left _ (by omega)

end aux_sym_4781.AuxNs2318
