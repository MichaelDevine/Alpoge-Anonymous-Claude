import Proofs.NumberField.NumberFieldMvpolyPoly98
import Proofs.NumberField.NumberFieldPlaceMvpoly114
import Proofs.General.AuxLemmas1209
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly21

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open aux_sym_10058 AuxNs5932
open D (aux_sym_1615 aux_decl_457 aux_sym_4230)

theorem aux_le_lem_5718 {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : aux_sym_1615 a N ≤ s ^ 8 ∧ auxDef_1480 a N + 1 ≤ s ^ 15 ∧
    auxDef_10293 a N + 1 ≤ s ^ 10 ∧ auxDef_9253 a N + auxDef_11893 a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : aux_sym_1615 a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold aux_sym_1615 aux_decl_457 aux_sym_4230
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : auxDef_1480 a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold auxDef_1480 auxDef_4771
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold auxDef_10293
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold auxDef_9253 auxDef_13136 auxDef_2057 auxDef_11893
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem aux_lem_1077 {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ aux_sym_1615 (28 * δ ^ 9) N ^ g) :
    aux_sym_3671 auxDef_1480 auxDef_10293 auxDef_9253 auxDef_11893 (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have h_step_256 : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have h_step_24143 : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have h_step_17156 : 16 ≤ s := by omega
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_le_lem_5718 hs h_step_17156
  have aux_sym_4544 : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold aux_sym_3671; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ h_step_17156
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem aux_le_lem_2789 {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have aux_sym_6438 : 1 ≤ x ^ e := one_le_pow₀ h1
  have aux_sym_6135 : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have aux_sym_1912 : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [aux_sym_6135]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have aux_sym_3389 : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have aux_sym_8407 : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have aux_sym_6691 : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left aux_sym_8407 hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have aux_sym_5404 : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) aux_sym_6438
  have aux_sym_9087 : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) aux_sym_1912).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have aux_sym_7089 := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem aux_lem_33159 {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem aux_lem_28214 (hC : numberFieldDef_30) : numberFieldDef_31 := by
  intro δ K _ _ i G H aux_sym_8921 h_step_30432 hH P hP j
  obtain ⟨N, hN, G', α, β, lam, h_step_15124, h_step_53698, h_step_31441⟩ := aux_lem_26280 aux_lem_7116 aux_sym_5772
    (aux_lem_19531 aux_lem_22259 aux_sym_4612 (aux_lem_18545 aux_sym_4612) aux_sym_5772 aux_sym_4433) aux_lem_5368
    aux_decl_360 aux_decl_884 δ K i G H aux_sym_8921 h_step_30432 hH
  obtain ⟨B, hB, h_step_31614⟩ := hC _ (D.aux_le_lem_1374 (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := h_step_15124.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h_step_8519 : 0 ≤ H := (D.AuxNs6858.aux_le_lem_1098 _).trans (hH 0)
  have hT := aux_le_lem_6563.trans (le_of_number_field_lem_14 K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + aux_sym_7889 K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + fieldTermInternal K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_of_number_field_lem_14 K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (aux_lem_1077 hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := aux_lem_33159 rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases h_step_31441 P hP j with h | ⟨s, t, hst, h⟩
  · exact aux_le_lem_2789 (C := 1) (t := aux_sym_4157.ht (P j)) hx h_step_8519 hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.AuxNs6858.aux_le_lem_1098 (P j)]) (one_le_pow₀ (by linarith))))
  · exact aux_le_lem_2789 hx h_step_8519 hT (Nat.cast_nonneg _) hb he (h_step_53698.trans hfe)
      (aux_le_lem_8939 aux_lem_26923 aux_lem_27334 aux_lem_29220 aux_lem_24077 D.aux_lem_1169 (h_step_31614 K) h_step_15124 hst) h

end aux_sym_5167.AuxNs4750.AuxNs3829
