module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleEuclidEq12Part2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleGermPart2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

namespace ConvexMeasureNs1534
variable {P : Type} {G : ConvexMeasureNs1390 P}

theorem tendsto_eq_of_has_deriv_lem {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hn : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) (hyperfilter ℕ) atTop := by
    simpa using tendsto_natCast_atTop_atTop.mono_left
      (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  simpa [div_eq_inv_mul] using h.hasFDerivAt.lim k hn

theorem convex_measure_eq_lem_6232 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 a b r) b τ) = G.d q (G.polynomial_rings_eq_lem_2166 a b (r + τ * (1 - r))) := by
  have h1 := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.2 hr.2)
  refine convex_measure_eq_zero_lem_1036 _ (convex_measure_eq_zero_lem_222 G ⟨by nlinarith [mul_nonneg hτ.1 (sub_nonneg.2 hr.2), hr.1],
    by linarith [hr.2]⟩ ((G.tensor_liouville_le_lem_212 a (G.polynomial_rings_eq_lem_2166 a b r) _).trans_eq ?_) (le_of_eq ?_)) q
  · rw [convex_measure_mem_lem_72 G a b hr, convex_measure_mem_lem_72 G _ b hτ, convex_measure_eq_zero_lem_756 G a b hr]; ring
  · rw [convex_measure_eq_zero_lem_756 G _ b hτ, convex_measure_eq_zero_lem_756 G a b hr]; ring

theorem convex_measure_eq_lem_5408 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 (G.polynomial_rings_eq_lem_2166 a b r) a τ) = G.d q (G.polynomial_rings_eq_lem_2166 a b (r - τ * r)) := by
  have hza : G.d (G.polynomial_rings_eq_lem_2166 a b r) a = r * G.d a b := by rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G a b hr]
  have h1 := mul_le_mul_of_nonneg_right hτ.2 hr.1
  refine convex_measure_eq_zero_lem_1036 _ (convex_measure_eq_zero_lem_222 G
    ⟨by linarith [hr.1], by linarith [hr.2, mul_nonneg hτ.1 hr.1]⟩
    (le_of_eq ?_) ((G.tensor_liouville_le_lem_212 _ (G.polynomial_rings_eq_lem_2166 a b r) b).trans_eq ?_)) q
  · rw [G.log_card_ne_zero_lem, convex_measure_eq_zero_lem_756 G _ a hτ, hza]; ring
  · rw [G.log_card_ne_zero_lem _ (G.polynomial_rings_eq_lem_2166 a b r), convex_measure_mem_lem_72 G _ a hτ, hza, convex_measure_eq_zero_lem_756 G a b hr]; ring

noncomputable def poly_eq_lem_2 {Q : Type} (convex_measure_eq_lem_4730 : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then convex_measure_eq_lem_4730 b (t / β) else convex_measure_eq_lem_4730 a (-t / α)

namespace ConvexMeasureConeNs22
variable {Q : Type} {G₁ : LogPlacedTensorCost Q} {convex_measure_eq_lem_4730 : P → ℝ → Q}

theorem convex_measure_prop_lem_1104 {z a b : P} (h : ConvexMeasureConeNs22 G z G₁ convex_measure_eq_lem_4730) (hab : G.d a b = G.d z a + G.d z b)
    (ha : 0 < G.d z a) (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (G.d z a) (G.d z b) s) (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (G.d z a) (G.d z b) t) =
      |s - t| := by
  have key : ∀ u v : ℝ, 0 ≤ u → v < 0 →
      G₁.d (convex_measure_eq_lem_4730 b (u / G.d z b)) (convex_measure_eq_lem_4730 a (-v / G.d z a)) = |u - v| := fun u v hu core_arithmetic_eq_lem_15176 => by
    rw [G₁.log_card_ne_zero_lem, h.core_arithmetic_eq_lem_6218 hab (div_nonneg (by linarith) ha.le) (div_nonneg hu hb.le),
      div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne', abs_of_nonneg (by linarith)]
    ring
  unfold poly_eq_lem_2
  split_ifs with hs ht ht
  · rw [h.abs_le_lem_72 _ (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div,
      abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
  · exact key s t hs (not_le.1 ht)
  · rw [G₁.log_card_ne_zero_lem, key t s ht (not_le.1 hs), abs_sub_comm]
  · rw [h.abs_le_lem_72 _ (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div,
      abs_div, abs_of_pos ha, div_mul_cancel₀ _ ha.ne', abs_sub_comm s t]
    congr 1; ring

theorem convex_measure_le_of_has_deriv_lem_2 {a b q : P} {r κ : ℝ} (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁ convex_measure_eq_lem_4730)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (convex_measure_eq_lem_4730 q s) (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) * κ * t + (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk := tendsto_eq_of_has_deriv_lem hd (t / G.d a b)
  have h_step_hyp_57614 : G.d (G.polynomial_rings_eq_lem_2166 a b r) q = G.d q (G.polynomial_rings_eq_lem_2166 a b r) := G.log_card_ne_zero_lem ..
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
  unfold poly_eq_lem_2
  split_ifs with ht
  · have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr1) hab
    refine (h.core_arithmetic_le_of_tendsto_lem_4 b q hs (div_nonneg ht hβ.le) (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [core_arithmetic_ne_zero_lem_786 (div_nonneg ht hβ.le)] with n ⟨hn, hm⟩
      rw [convex_measure_eq_lem_6232 a b q hr' hm, h_step_hyp_57614]
      congr 4; field_simp
    · rw [convex_measure_eq_zero_lem_756 G a b hr', div_mul_cancel₀ _ hβ.ne', h_step_hyp_57614]; field_simp; ring
  · have hα : 0 < r * G.d a b := mul_pos hr0 hab
    have ht' : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) hα.le
    refine (h.core_arithmetic_le_of_tendsto_lem_4 a q hs ht' (hk.congr' ?_)).trans_eq ?_
    · filter_upwards [core_arithmetic_ne_zero_lem_786 ht'] with n ⟨hn, hm⟩
      rw [convex_measure_eq_lem_5408 a b q hr' hm, h_step_hyp_57614]
      congr 4; field_simp; ring
    · rw [G.log_card_ne_zero_lem _ a, convex_measure_mem_lem_72 G a b hr', div_mul_cancel₀ _ hα.ne', h_step_hyp_57614]; field_simp; ring

theorem convex_measure_prop_of_has_deriv_abs_lem {a b q : P} {r θ : ℝ} (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁ convex_measure_eq_lem_4730)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    ConvexMeasureNs1208 G₁ (poly_eq_lem_2 convex_measure_eq_lem_4730 a b (r * G.d a b) ((1 - r) * G.d a b)) (convex_measure_eq_lem_4730 q s)
      (s • G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hX : ∀ t, dist (s • G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlaneR2) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) * Real.cos θ * t + (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 :=
    fun t => by
      rw [euclid_eq_lem_12]; simp
      linear_combination (s * G.d q (G.polynomial_rings_eq_lem_2166 a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine convex_measure_prop_of_abs_lem_6 G₁ hγ (fun t => (h.convex_measure_le_of_has_deriv_lem_2 hr hab hd hs t).trans_eq (hX t).symm) 0 ?_
  rw [← pow_left_inj₀ (G₁.tensor_liouville_eq_zero_lem_14 ..) dist_nonneg two_ne_zero, hX, poly_eq_lem_2, if_pos le_rfl, zero_div,
    G₁.log_card_ne_zero_lem, h.core_arithmetic_le_lem_1348 _ _ hs, G.log_card_ne_zero_lem]
  ring

end ConvexMeasureConeNs22

theorem convex_measure_prop_of_has_deriv_lem_2 {Q₁ : Type} {G₁ : ConvexMeasureNs1390 Q₁} {convex_measure_eq_lem_4730 : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : ConvexMeasureConeNs22 G (G.polynomial_rings_eq_lem_2166 a b r) G₁.toLogPlacedTensorCost convex_measure_eq_lem_4730) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlaneR2}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.polynomial_rings_eq_lem_2166 a b r) • !₂[Real.cos θ, Real.sin θ]) (h_step_hyp_9322 : 0 < Q 1) {T : ℝ}
    (hT : 1 < T) :
    ∃ f : EuclideanPlaneR2 → Q₁, (∀ p ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      ∀ p' ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < T * Q 1}, G₁.d (f p) (f p') = dist p p') ∧
        ∀ i, G₁.d (f (![A, B, Q] i)) (convex_measure_eq_lem_4730 (![a, b, q] i) 1) = 0 := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have hza : G.d (G.polynomial_rings_eq_lem_2166 a b r) a = r * G.d a b := by rw [G.log_card_ne_zero_lem, convex_measure_mem_lem_72 G a b hr']
  have hzb := convex_measure_eq_zero_lem_756 G a b hr'
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have hγ := h.convex_measure_prop_lem_1104 (a := a) (b := b) (by rw [hza, hzb]; ring) (hza ▸ hα) (hzb ▸ hβ)
  rw [hza, hzb] at hγ
  have val_fld_2864 : 0 < T := by linarith
  obtain ⟨f, hf, hf'⟩ := abs_lt_of_diff_on_diff_lem_8 G₁ hγ (q := convex_measure_eq_lem_4730 q T) (Q := T • Q) (mul_pos val_fld_2864 h_step_hyp_9322)
    (by rw [hQ]; exact h.convex_measure_prop_of_has_deriv_abs_lem hr hd hab hγ val_fld_2864.le)
  have e0 : ∀ s, f !₂[s, 0] = G₁.polynomial_rings_eq_lem_2166 (poly_eq_lem_2 convex_measure_eq_lem_4730 a b _ _ s) (convex_measure_eq_lem_4730 q T) 0 := fun s => by
    simpa using hf' s 0 zero_lt_one
  have val_fld_5822 : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · show G₁.d (f A) (convex_measure_eq_lem_4730 a 1) = 0
    rw [hA, e0, poly_eq_lem_2, if_neg (not_le.2 (by linarith)), neg_neg, div_self hα.ne']
    exact convex_measure_eq_lem_1182 G₁ _ _
  · show G₁.d (f B) (convex_measure_eq_lem_4730 b 1) = 0
    rw [hB, e0, poly_eq_lem_2, if_pos hβ.le, div_self hβ.ne']
    exact convex_measure_eq_lem_1182 G₁ _ _
  · have e := hf' 0 T⁻¹ val_fld_5822
    rw [smul_smul, inv_mul_cancel₀ val_fld_2864.ne', one_smul,
      show (1 - T⁻¹) • (!₂[0, 0] : EuclideanPlaneR2) = 0 by ext j; fin_cases j <;> simp, zero_add] at e
    show G₁.d (f Q) (convex_measure_eq_lem_4730 q 1) = 0
    rw [e, poly_eq_lem_2, if_pos le_rfl, zero_div, G₁.log_card_ne_zero_lem]
    refine convex_measure_eq_zero_lem_222 G₁ ⟨(inv_pos.2 val_fld_2864).le, val_fld_5822.le⟩ ?_ ?_
    · rw [h.core_arithmetic_le_lem_1348 _ _ zero_le_one, h.core_arithmetic_le_lem_1348 _ _ val_fld_2864.le, one_mul, inv_mul_cancel_left₀ val_fld_2864.ne']
    · rw [h.abs_le_lem_72 _ zero_le_one val_fld_2864.le, h.core_arithmetic_le_lem_1348 _ _ val_fld_2864.le, abs_sub_comm,
        abs_of_pos (by linarith)]
      exact le_of_eq (by field_simp)

theorem convex_abs_le_lem (h : ℝ) : Convex ℝ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < h} :=
  have hl : IsLinearMap ℝ fun w : EuclideanPlaneR2 => w 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  (convex_halfSpace_ge hl 0).inter (convex_halfSpace_lt hl h)

theorem cont_has_deriv_abs_le_lem {h : ℝ} {c : EuclideanPlaneR2} (h0 : 0 < c 1) (h1 : c 1 < h) :
    {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  mem_of_superset ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : EuclideanPlaneR2 →L[ℝ] ℝ).continuous
    ).mem_nhds ⟨h0, h1⟩) fun _ hw => ⟨hw.1.le, hw.2⟩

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
  have h_step_hyp_9322 : 0 < Q 1 := by
    rw [hQ]; simpa using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  obtain ⟨f, hf, h_finrank_le_hyp_130⟩ := convex_measure_prop_of_has_deriv_lem_2 hcone hr hab hd hA hB hQ h_step_hyp_9322
    (lt_add_of_pos_right 1 (div_pos hc h_step_hyp_9322))
  rw [show (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 by field_simp] at hf
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlaneR2 | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := by
    intro i; fin_cases i <;> simp [hA, hB, hc, h_step_hyp_9322.le] <;> linarith
  obtain ⟨F', hhom, h_step_hyp_48954, hle⟩ := G₁.convex_measure_le_of_convex_lem_6 f _ (convex_abs_le_lem _) c
    (cont_has_deriv_abs_le_lem hc (by linarith)) hf
  refine ⟨F', hhom, fun O hO => h_step_hyp_48954 O (absDef_164 O hO), fun x N ε l hN hε hl h_step_hyp_20834 => ?_⟩
  calc _ ≤ G₁.val { x with y := fun v => f (∑ j, l v j • ![A, B, Q] j) } :=
        (hle _ fun v => by
          simpa using (convex_abs_le_lem _).sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
          ).trans_eq (by simp)
    _ ≤ G₁.val { x with y := fun v => convex_measure_eq_lem_4730 (x.y v) 1 } + ε * N :=
      G₁.tensor_liouville_prop_lem_156 (x := { x with y := fun v => convex_measure_eq_lem_4730 (x.y v) 1 }) hN _ hε fun v => by
        refine convex_measure_le_lem_342 _ hε ((sum_le_of_convex_lem _ f _ (convex_abs_le_lem _) hf _ hmem _ (hl v).1 (hl v).2
          _).trans ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _)
            ((hl v).1 i)).trans (h_step_hyp_20834 v)))
        rw [convex_measure_eq_zero_lem_1036 _ (h_finrank_le_hyp_130 i)]
        exact pow_le_pow_left₀ (G₁.tensor_liouville_eq_zero_lem_14 ..) (hcone.core_arithmetic_le_lem_1920 _ _) 2
    _ ≤ G.val x + ε * N := by linarith [zmodDef_48 x]

end ConvexMeasureNs1534

end PlacedTensorLiouville
