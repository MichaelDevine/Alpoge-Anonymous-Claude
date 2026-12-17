import Mathlib

set_option autoImplicit false
namespace AuxNs5875.AuxNs6568

theorem aux_le_lem_2576 {h h' R β U P : ℝ} (h_step_31829 : 0 ≤ β) (aux_sym_7338 : 0 ≤ U) (aux_sym_918 : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (aux_sym_7858 : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u aux_sym_918
  have aux_sym_2765 : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U aux_sym_7338]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (aux_sym_2765 (by linarith))
  have a3 := aux_sym_7858.trans (aux_sym_2765 (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [aux_sym_2765 a2, aux_sym_2765 s0, aux_sym_2765 (aux_sym_2765 s0)]))
  linarith [aux_sym_2765 s0, aux_sym_2765 (aux_sym_2765 s0), aux_sym_2765 (aux_sym_2765 (aux_sym_2765 s0))]

theorem aux_sym_373 {h h' hM L s σ δ U W Y lL aux_sym_10316 aux_sym_741 H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h_step_43083 : 0 ≤ L) (aux_sym_4540 : 1 ≤ U) (aux_sym_5737 : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (h_step_8415 : s ≤ δ) (h_step_52365 : 1 ≤ δ) (h_step_34572 : δ ≤ U * X) (aux_sym_7695 : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : aux_sym_10316 ≤ 2) (cH : aux_sym_741 ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (aux_sym_1323 : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (aux_sym_1492 : 2 * c + 2 + 1 ≤ Q) (aux_sym_4257 : U + 1 ≤ Q)
    (e1 : L ≤ aux_sym_10316 * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (aux_sym_755 : hM ≤ U * (h' + 1))
    (aux_sym_7858 : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (aux_sym_741 + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have aux_sym_7338 : 0 ≤ U := by linarith
  have aux_sym_8729 : 1 ≤ X := by linarith
  have aux_sym_8256 : U ≤ U ^ 3 := le_self_pow₀ aux_sym_4540 three_ne_zero
  have aux_sym_3415 : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left aux_sym_7695 aux_sym_7338, le_mul_of_one_le_left H0 aux_sym_4540]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_8729
  generalize U * X = D at h_step_34572 d1 d2
  have D1 : 1 ≤ D := h_step_52365.trans h_step_34572
  have aux_sym_6713 : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) aux_sym_1492))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) h_step_34572 _).trans (pow_le_pow_right₀ D1 (by omega))) aux_sym_5737
  have aux_sym_8244 : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have aux_sym_10718 : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h_step_34572 2
  generalize D ^ (2 * c + 2) = G at aux_sym_6713 g1 g2
  generalize (Q * X : ℝ) ^ Q = T at aux_sym_6713
  have aux_sym_10825 : 1 ≤ G := by linarith
  have aux_sym_2778 : Y ≤ W * G := (le_mul_of_one_le_left aux_sym_3415 h_step_52365).trans g2
  have aux_sym_6643 : 0 ≤ W * G := aux_sym_3415.trans aux_sym_2778
  have h_step_31792 : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (h_step_8415.trans h_step_34572) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have aux_sym_7014 := mul_le_mul_of_nonneg_left (add_le_add (h_step_31792 lL (by linarith)) ((mul_le_mul_of_nonneg_right h_step_8415 aux_sym_3415).trans g2)) (aux_sym_7338.trans aux_sym_8256)
  have aux_sym_619 := h_step_31792 ((3 * (H + U) + 1) / 4) (by linarith)
  have aux_sym_2634 := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have aux_sym_6603 := mul_le_mul aux_sym_8256 aux_sym_2778 aux_sym_3415 (aux_sym_7338.trans aux_sym_8256)
  have h_step_14060 := le_mul_of_one_le_left aux_sym_3415 aux_sym_4540
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have aux_sym_5336 : aux_sym_10316 * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [aux_sym_5944]; linarith
  have aux_sym_5555 : Y + δ ^ 2 ≤ Z := by rw [aux_sym_5944]; linarith
  have aux_sym_3657 : U * Y + δ + aux_sym_741 + U ≤ Z := by rw [aux_sym_5944]; linarith
  have aux_sym_9236 : 2 * U * β * Z ≤ T := by
    rw [aux_sym_5944, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right aux_sym_1323 (by linarith)).trans aux_sym_6713
  have aux_sym_10725 : 1 ≤ Z := by linarith [one_le_pow₀ h_step_52365 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have aux_sym_918 : 1 ≤ P := by linarith
  have AuxStruct134 : U ≤ P := by linarith
  have h_step_39726 : 1 ≤ β := by linarith [one_le_pow₀ aux_sym_918 (n := 4)]
  have aux_sym_8380 : 0 ≤ h + h' + L := by linarith
  have aux_sym_3389 : 0 ≤ (h + h' + L) / β := by positivity
  have aux_sym_8407 : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ aux_sym_8380) (aux_sym_7338.trans aux_sym_8256)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) aux_sym_3389))
  have aux_sym_6691 : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 aux_sym_7858 aux_sym_3389 aux_sym_8407 aux_sym_6691
  have aux_sym_5404 := mul_le_mul_of_nonneg_right AuxStruct134 aux_sym_3389
  have aux_sym_9087 := mul_le_mul_of_nonneg_right AuxStruct134 h1
  have aux_sym_7089 := mul_nonneg aux_sym_7338 aux_sym_3389
  have aux_sym_4226 := mul_nonneg aux_sym_7338 h1
  have r := aux_le_lem_2576 (U := Z) aux_sym_3389 (by linarith) aux_sym_918 (hβ ▸ aux_sym_6691) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) aux_sym_7338).trans (mul_le_mul_of_nonneg_right AuxStruct134 (by linarith))))
    (aux_sym_7858.trans ((mul_le_mul_of_nonneg_left (by linarith) aux_sym_7338).trans (mul_le_mul_of_nonneg_right AuxStruct134 (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le h_step_39726 aux_sym_10725
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) aux_sym_4540
  have aux_sym_1252 := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) aux_sym_7338
  exact ⟨by linarith, by linarith⟩
end AuxNs5875.AuxNs6568
