module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleEuclidEq12
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleGerm

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type} {G : ConvexMeasureNs1390 P}

theorem tendsto_eq_of_has_deriv_lem {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem convex_measure_eq_lem_6232 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 a b r) b τ) = G.d q (G.polynomial_rings_eq_lem_2166 a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (convex_measure_eq_zero_lem_1036 _ (convex_measure_eq_zero_lem_222 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [abs_eq_lem_808 G a b hr hm, convex_measure_eq_zero_lem_756 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [convex_measure_eq_zero_lem_756 G a b hm, convex_measure_eq_zero_lem_756 G a b hr]; ring

theorem convex_measure_eq_lem_5408 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 a b r) a τ) = G.d q (G.polynomial_rings_eq_lem_2166 a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (convex_measure_eq_zero_lem_1036 _ (convex_measure_eq_zero_lem_222 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [abs_eq_lem_808 G a b hr hm, G.log_card_ne_zero_lem _ a, convex_measure_mem_lem_72 G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.log_card_ne_zero_lem _ a, G.log_card_ne_zero_lem _ a, convex_measure_mem_lem_72 G a b hm, convex_measure_mem_lem_72 G a b hr]; ring

noncomputable def poly_eq_lem_2 {Q : Type} (convex_measure_eq_lem_4730 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then convex_measure_eq_lem_4730 b (t / β) else convex_measure_eq_lem_4730 a (-t / α)

namespace ConvexMeasureConeNs22
variable {Q : Type} {G₁ : LogPlacedTensorCost Q} {convex_measure_eq_lem_4730 : P → ℝ → Q}

theorem convex_measure_prop_lem_1104 {z a b : P} (h : ConvexMeasureConeNs22 G z G₁ convex_measure_eq_lem_4730) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (G.d z a) (G.d z b) s) (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (G.d z a) (G.d z b) t) = |s - t| := by
  have matrix_linear_eq_lem_3368 : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (convex_measure_eq_lem_4730 a (-t / G.d z a)) (convex_measure_eq_lem_4730 b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.core_arithmetic_eq_lem_6218 hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold poly_eq_lem_2
  split_ifs with hs ht ht
  · rw [h.abs_le_lem_72 b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.log_card_ne_zero_lem, matrix_linear_eq_lem_3368 s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [matrix_linear_eq_lem_3368 t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.abs_le_lem_72 a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem convex_measure_le_of_has_deriv_lem_2 {a b q : P} {r κ : ℝ} (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁ convex_measure_eq_lem_4730) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (convex_measure_eq_lem_4730 q s) (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) * κ * t + (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold poly_eq_lem_2
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.core_arithmetic_le_of_tendsto_lem_4 b q hs hτ ((tendsto_eq_of_has_deriv_lem        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [core_arithmetic_ne_zero_lem_786 hτ] with n         ⟨hn, hn'⟩
      rw [convex_measure_eq_lem_6232 a b q hr' hn', G.log_card_ne_zero_lem       _ q]
      congr 4
      field_simp
    · rw [convex_measure_eq_zero_lem_756 G a b hr', G.log_card_ne_zero_lem _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.core_arithmetic_le_of_tendsto_lem_4 a q hs hτ ((tendsto_eq_of_has_deriv_lem hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [core_arithmetic_ne_zero_lem_786 hτ] with n ⟨hn, hn'⟩
      rw [convex_measure_eq_lem_5408 a b q hr' hn', G.log_card_ne_zero_lem _ q]
      congr 4
      field_simp
      ring
    · rw [G.log_card_ne_zero_lem _ a, convex_measure_mem_lem_72 G a b hr', G.log_card_ne_zero_lem _ q]
      field_simp
      ring

theorem convex_measure_prop_of_has_deriv_abs_lem {a b q : P} {r θ : ℝ} (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁ convex_measure_eq_lem_4730) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    ConvexMeasureNs1208 G₁ (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b)) (convex_measure_eq_lem_4730 q s)
      (s • G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlaneR2) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) * Real.cos θ * t + (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 := fun t => by
    simp only [euclid_eq_lem_12, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine convex_measure_prop_of_abs_lem_6 G₁ hγ (fun t => (h.convex_measure_le_of_has_deriv_lem_2 hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.tensor_liouville_eq_zero_lem_14 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, poly_eq_lem_2, ite_eq_left le_rfl, zero_div, G₁.log_card_ne_zero_lem, h.core_arithmetic_le_lem_1348 b q hs, G.log_card_ne_zero_lem _ q]
  ring

end ConvexMeasureConeNs22

theorem convex_measure_prop_of_has_deriv_lem_2 {Q₁ : Type} {G₁ : ConvexMeasureNs1390 Q₁} {convex_measure_eq_lem_4730 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁.toLogPlacedTensorCost convex_measure_eq_lem_4730) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlaneR2}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]) (h_step_hyp_9322 : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : EuclideanPlaneR2 → Q₁, (∀ p ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (convex_measure_eq_lem_4730 (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have val_fld_2864 : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.polynomial_rings_eq_lem_2166 a b r) a = r * G.d a b := by rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G a b hr']
  have hb := convex_measure_eq_zero_lem_756 G a b hr'
  have hγ := h.convex_measure_prop_lem_1104 (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have h_eq_hyp_1944 := h.convex_measure_prop_of_has_deriv_abs_lem hr hd hab hγ val_fld_2864.le
  rw [← hQ] at h_eq_hyp_1944
  obtain ⟨f, hf, h_eq_hyp_6910⟩ := abs_lt_of_diff_on_diff_lem_8 G₁ hγ (Q := T • Q) (mul_pos val_fld_2864 h_step_hyp_9322) h_eq_hyp_1944
  have h_step_hyp_54604 : ∀ s, G₁.d (f !₂[s, 0]) (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := h_eq_hyp_6910 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, convex_measure_eq_lem_1182]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := h_step_hyp_54604 (-(r * G.d a b))
    rwa [poly_eq_lem_2, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := h_step_hyp_54604 ((1 - r) * G.d a b)
    rwa [poly_eq_lem_2, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := h_eq_hyp_6910 0 T⁻¹ hl
    have matrix_linear_exists_lem_288 : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : EuclideanPlaneR2) = Q := by
      ext i; fin_cases i <;> simp [val_fld_2864.ne']
    rw [matrix_linear_exists_lem_288, poly_eq_lem_2, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (convex_measure_eq_lem_4730 q 1) = 0
    rw [hf, G₁.log_card_ne_zero_lem]
    refine convex_measure_eq_zero_lem_222 G₁ ⟨inv_nonneg.2 val_fld_2864.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.core_arithmetic_le_lem_1348 b q zero_le_one, h.core_arithmetic_le_lem_1348 b q val_fld_2864.le]
      field_simp
    · rw [h.abs_le_lem_72 q zero_le_one val_fld_2864.le, h.core_arithmetic_le_lem_1348 b q val_fld_2864.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convex_abs_le_lem (h : ℝ) : Convex ℝ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : EuclideanPlaneR2 => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem cont_has_deriv_abs_le_lem {h : ℝ} {c : EuclideanPlaneR2} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : EuclideanPlaneR2 => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem convex_measure_prop_of_has_deriv_lem (G : ConvexMeasureNs1390 P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.polynomial_rings_eq_lem_2166 a b r))
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlaneR2) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.WittSubspaceNs908 ∧ (∀ O, G.TensorLiouvilleNs16 O → F'.TensorLiouvilleNs16 O) ∧
      ∀ (x : CoreArithmeticNs444 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.CoreArithmeticNs948 N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, convex_measure_eq_lem_4730, absDef_164, zmodDef_48, hcone⟩ := SchemesCurvesNs690 G (G.polynomial_rings_eq_lem_2166 a b r)
  have h_step_hyp_9322 : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc h_step_hyp_9322)
  have h_le_hyp_3772 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, h_det_hyp_6⟩ := convex_measure_prop_of_has_deriv_lem_2 hcone hr hab hd hA hB hQ h_step_hyp_9322 hT
  rw [h_le_hyp_3772] at hf
  have hH := convex_abs_le_lem (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos h_step_hyp_9322 hc
    · simpa [hB] using add_pos h_step_hyp_9322 hc
    · simpa [h_step_hyp_9322.le] using hc
  obtain ⟨F', hhom, h_step_hyp_48954, hle⟩ := G₁.convex_measure_le_of_convex_lem_6 f _ hH c (cont_has_deriv_abs_le_lem hc (lt_add_of_pos_left _ h_step_hyp_9322)) hf
  refine ⟨F', hhom, fun O hO => h_step_hyp_48954 O (absDef_164 O hO), fun x N ε l hN hε hl h_step_hyp_20834 => ?_⟩
  have matrix_linear_mem_of_ideal_lem_42 : ∀ v, G₁.d (convex_measure_eq_lem_4730 (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine convex_measure_le_lem_342 _ hε ((sum_le_of_convex_lem _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (h_step_hyp_20834 v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [convex_measure_eq_zero_lem_1036 _ (h_det_hyp_6 i)]
    exact pow_le_pow_left₀ (G₁.tensor_liouville_eq_zero_lem_14 ..) (hcone.core_arithmetic_le_lem_1920 _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.tensor_liouville_prop_lem_156 (x := { x with y := fun v => convex_measure_eq_lem_4730 (x.y v) 1 }) hN _ hε matrix_linear_mem_of_ideal_lem_42
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (zmodDef_48 x) _))

end ConvexMeasureNs1534

end PlacedTensorLiouville
