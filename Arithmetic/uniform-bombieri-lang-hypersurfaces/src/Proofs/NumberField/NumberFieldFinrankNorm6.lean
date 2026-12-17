import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.NumberField.NumberFieldFinrankLog18

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_279
open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_279

namespace AuxNs1861

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (hx : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, h0, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, h0, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, h3⟩

theorem aux_le_lem_8392 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 4 * b + 3 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem aux_sym_582 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((aux_le_lem_8392 hG _).trans' (by omega))

theorem aux_lem_192 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (aux_sym_582 hG k b)

theorem aux_le_lem_4634 (g s : ℕ) (hs : 4 * g + 3 ≤ s) :
    1 ≤ (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) := by
  have hs' : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have ha : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have e : (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) =
      (((g : ℝ) + 2) * ((s : ℝ) - 1)) / (((g : ℝ) + 1) * ((s : ℝ) + 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

end AuxNs1861

theorem AuxNs1861 : auxDef_5656 := by
  intro aux_sym_10018 norm G G₁ G' hG hlift hdesc aux_sym_5102 g d aux_sym_4448 F _ _ y hy
  have hr0 : 0 < finrank ℚ F := Module.finrank_pos
  have hr : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast hr0
  have h_step_54435 : (0 : ℝ) < (finrank ℚ F : ℝ) := by linarith
  have hL : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hP : 0 ≤ primeSum_2 (placeDef_6 y) := (aux_sym_10018.1 F (placeDef_6 y) (placeDef_6 y)).1
  have ht : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have := Real.log_nonneg hr
    linarith
  have hε : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  have aux_sym_3785 : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ (G' g : ℝ) := by positivity
  have aux_sym_6589 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) :=
    Real.one_le_rpow ht hB0
  have hA : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg hL h_step_54435.le
  rcases norm F d y hy with h0 | ⟨d', y', rfl, hy', h_step_51736, h_step_48525, aux_sym_446, hdiff⟩
  · rw [h0, zero_div]
    refine add_nonneg (mul_nonneg (by linarith) (div_nonneg hP h_step_54435.le)) (mul_nonneg hB0 ?_)
    linarith
  obtain ⟨s, X, hs, hsG, aux_sym_9871, hspec, h_step_36500⟩ := hdesc (4 * g + 3) d' F y' (by omega) hy' h_step_51736 h_step_48525
  have h_step_22058 : G s ≤ G^[9] s := AuxNs1861.aux_lem_192 hG (i := 1) (by norm_num) s
  rcases aux_sym_5102 s d' X aux_sym_9871 F y' hy' hspec with hE | hineq
  · exact absurd (AuxNs1861.aux_lem_7501 h_step_22058 hE) h_step_36500
  simp only [] at hineq
  rw [aux_sym_446] at hineq
  have hG₁ := hlift.1
  have aux_sym_1276 : 2 * G s + 1 ≤ G' g := by
    have a1 : G s ≤ G₁ (4 * g + 3) := h_step_22058.trans hsG
    have a2 : G₁ (4 * g + 3) ≤ G₁ (G₁ g) :=
      hG₁.1 (AuxNs1861.aux_le_lem_8392 hG₁ g)
    have a3 : 2 * G₁ (G₁ g) + 1 ≤ G₁ (G₁ (G₁ g)) := by
      have := AuxNs1861.aux_le_lem_8392 hG₁ (G₁ (G₁ g))
      omega
    have aux_sym_6438 : G₁^[3] g ≤ G₁^[99] g := AuxNs1861.aux_lem_192 hG₁ (by norm_num) g
    have aux_sym_6135 := hlift.2 g
    have aux_sym_1912 : G₁^[3] g = G₁ (G₁ (G₁ g)) := rfl
    omega
  have h_step_31322 : 2 * (G s : ℝ) + 1 ≤ (G' g : ℝ) := by exact_mod_cast aux_sym_1276
  have h_step_13561 : (0 : ℝ) ≤ (G s : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G s) := one_le_pow₀ ht
  have huv : (1 + Real.log (finrank ℚ F)) ^ (G s) ≤
      (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have aux_sym_8602 : 0 ≤ logHeight y' / (finrank ℚ F : ℝ) := div_nonneg (logHeight_nonneg y') h_step_54435.le
  have h_step_2030 := AuxNs1861.aux_le_lem_4634 g s hs
  have hc0 : 0 ≤ 1 - 2 / ((s : ℝ) + 1) := by
    have : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hd : diffHeight_2 y / (finrank ℚ F : ℝ) ≤ logHeight y' / (finrank ℚ F : ℝ) + 1 := by
    rw [div_add_one h_step_54435.ne', div_le_div_iff_of_pos_right h_step_54435]
    exact hdiff
  set h := logHeight y' / (finrank ℚ F : ℝ)
  set Q := primeSum_2 (placeDef_6 y) / (finrank ℚ F : ℝ)
  set A := Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ)
  set u := (1 + Real.log (finrank ℚ F)) ^ (G s)
  set v := (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ)
  set ε := 1 / ((g : ℝ) + 1)
  set c := 1 - 2 / ((s : ℝ) + 1)
  have hQ : 0 ≤ Q := div_nonneg hP h_step_54435.le
  have h_step_4308 : 0 ≤ (G s : ℝ) * (A + u) := mul_nonneg h_step_13561 (by linarith)
  have h1 : h ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) := by
    calc h ≤ h * ((1 + ε) * c) := le_mul_of_one_le_right aux_sym_8602 h_step_2030
      _ = (1 + ε) * (c * h) := by ring
      _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) :=
          mul_le_mul_of_nonneg_left hineq (by linarith)
  have h2 : (1 + ε) * ((G s : ℝ) * (A + u)) + 1 ≤ (G' g : ℝ) * (A + v) := by
    have aux_sym_8407 : (1 + ε) * ((G s : ℝ) * (A + u)) ≤ 2 * ((G s : ℝ) * (A + v)) := by
      apply mul_le_mul (by linarith) _ h_step_4308 (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) h_step_13561
    have aux_sym_6691 : (2 * (G s : ℝ) + 1) * (A + v) ≤ (G' g : ℝ) * (A + v) :=
      mul_le_mul_of_nonneg_right h_step_31322 (by linarith)
    nlinarith
  calc diffHeight_2 y / (finrank ℚ F : ℝ) ≤ h + 1 := hd
    _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) + 1 := by linarith
    _ = (1 + ε) * Q + ((1 + ε) * ((G s : ℝ) * (A + u)) + 1) := by ring
    _ ≤ (1 + ε) * Q + (G' g : ℝ) * (A + v) := by linarith

end aux_sym_5167.aux_sym_7962.AuxNs2938
