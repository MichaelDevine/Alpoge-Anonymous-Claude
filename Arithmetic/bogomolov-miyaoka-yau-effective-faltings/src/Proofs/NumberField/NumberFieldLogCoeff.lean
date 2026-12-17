import Proofs.Measure.MeasureIntegralNumberField7
import Proofs.NumberField.NumberFieldMvpolyLog7

open NumberField Height Module aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968

theorem aux_lem_6304 {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : numberFieldMvpolyFinrankDef_46 δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : numberFieldMvpolyFinrankDef_46 δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem aux_lem_22855 (aux_sym_3472 : auxDef_1326) {H : ℕ → ℕ} (hH : aux_sym_8606 H)
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    numberFieldMvpolyFinrankDef_46 δ s (1 / (s + 1)) (aux_sym_1727 H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < aux_sym_2928 δ := Nat.choose_pos (by omega)
  have sq : aux_sym_2928 δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : aux_sym_2928 δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine aux_lem_6304 (aux_sym_3472 δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have aux_sym_7758 : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.aux_le_lem_7996 (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.aux_le_lem_9759 i aux_sym_7758)
    have a : small (aux_sym_2928 δ) ≤ H^[7] s := up (aux_le_lem_7862 hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.aux_sym_32 (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.aux_sym_266 (hH.aux_sym_266 b b) (hH.aux_sym_266 a a)
    have d := hH.aux_sym_266 (hH.up (hH.aux_le_lem_6 aux_sym_7758) (by norm_num : 1 + 1 ≤ 10)) (hH.aux_sym_351 (hH.up aux_sym_7758 (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.aux_sym_1554 (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem aux_lem_10861 {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → numberFieldMvpolyFinrankDef_46 δ s (1 / (s + 1)) (H s)) :
    auxDef_9408 := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, aux_lem_6304 (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end aux_sym_5167.aux_sym_7962.AuxNs1513
