module
public import Proofs.Measure.MeasureZmodPrime140
public import Proofs.Measure.MeasurableMeasureZmod42
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1394
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem dist_log_le_of_zmod_lem_14 (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : AuxNs3906 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (h_step_13890 : ∀ k ≤ r, distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 S n (aux_decl_837 r k (aux_sym_3755 r (r - k) k f))) (aux_decl_212 S n ϖ r 0 f))
    (h0 : ∀ E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (aux_decl_212 S n ϖ r 0 f E)) ≤ δ)
    {E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    dist (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * aux_sym_2804 (aux_sym_9505 W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := aux_sym_10207.aux_sym_142.dist_le_of_zmod_nnreal_lem_25 S hW hp hr hpr hn hϖ hf hδ h_step_13890 h0 hE
  have hhk : aux_sym_2804 (aux_decl_212 S n ϖ r 0 f E) ≤ aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) +
      dist (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) := by
    show dist (aux_decl_212 S n ϖ r 0 f E) 0 ≤ dist (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) 0 +
      dist (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E)
    linarith [dist_triangle (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) 0]
  have h_step_35219 : aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := aux_sym_9833.Cone.log_card_le_of_nnreal_lem_3 S (A := aux_sym_2849 r f) (fun α => aux_sym_10207.aux_sym_305.aux_lem_27407 hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [aux_sym_2849]
      split_ifs
      · have aux_sym_10106 : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast aux_sym_10106
      · positivity
  set d := dist (aux_decl_212 S n ϖ r 0 f E) (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) with hd
  set M := aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n (aux_sym_2849 r f) E) with hM
  set aux_sym_6047 := aux_sym_2804 (aux_sym_9505 W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * aux_sym_6047 + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_32500 : 0 ≤ aux_sym_6047 := aux_sym_10020.aux_sym_6881 _
  have h_step_12408 : 0 ≤ R := Real.sqrt_nonneg _
  have aux_sym_6653 : 0 ≤ d := dist_nonneg
  have h_step_41509 : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * aux_sym_6047 + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * aux_sym_6047 + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * aux_sym_6047 ≤ 12 * (r * aux_sym_6047) := by nlinarith [mul_nonneg hr0 h_step_32500]
    nlinarith [mul_nonneg hr0 h_step_12408]
  have aux_sym_989 : 0 ≤ b := by
    have : 0 ≤ M := aux_sym_10020.aux_sym_6881 _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have aux_sym_8090 := Real.sqrt_nonneg b
    have h_step_49918 := Real.sq_sqrt aux_sym_989
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 aux_sym_8090) hc) (sub_pos.2 hc),
      mul_nonneg aux_sym_8090 (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ h_step_41509
    have aux_sym_7858 : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right aux_sym_7858 e2
  have aux_sym_8090 : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have aux_sym_9233 : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add aux_sym_9233 aux_sym_8090
    _ = 100 * (r + 1) * (δ + √(δ * (r * aux_sym_6047 + r * R + r + 1))) := by rw [hG]; ring

end aux_sym_10207.aux_sym_142.AuxNs1394
