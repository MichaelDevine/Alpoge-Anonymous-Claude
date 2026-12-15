import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.LinearRecurrence.LinearRecurrenceNs72ContEventuallySeparable
import Proofs.LinearRecurrence.LinearRecurrenceRectanglRectangleLinearRecurrenceEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2042ContEq46
import Proofs.CoreArithmetic.CoreArithmeticNs1962CoreArithmeticMem

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

open LinearRecurrenceRectangleNs LinearRecurrenceNs72

variable {k d : ℕ}

private def IsLinearRecurrencePropPred (S : Frame k d) (u : Plane k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem card_eq_lem_574 (hP : CoreArithmeticStruct388) (hC : IsLinearRecurrenceEventuallyPred4) (S : Frame k d)
    (u : Plane k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (core_arithmetic_eq_of_has_deriv_lem_2 : β.re ∈ Ioo a b)
    (core_arithmetic_eq_of_has_deriv_lem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t) (hr : 0 < r)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have h_mem_hyp_2010 : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have h_card_eq_hyp_50 : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (prod_prop_lem T hT).1
  have h_step_hyp_45128 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, MatrixLinearNs2330 u T.re t :=
    fun T hT coeff_ne_zero_of_val_lem t => hreg _ (h_card_eq_hyp_50 T hT) t (Or.inl coeff_ne_zero_of_val_lem)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, h_step_hyp_55652⟩
    have matrix_eq_of_mvpoly_poly_lem_14 : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases h_cont_hyp_12 : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (prod_prop_lem T hT).2, fun h_cont_hyp_250 => h_step_hyp_55652 (Complex.ext h_cont_hyp_12 h_cont_hyp_250)⟩
      · exact Or.inl h_cont_hyp_12
    simpa [MatrixLinearNs2330] using hreg _ (h_card_eq_hyp_50 T hT) T.im matrix_eq_of_mvpoly_poly_lem_14
  have h_step_hyp_4800 : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T coeff_ne_zero_of_val_lem hT => coeff_ne_zero_of_val_lem (by rw [mem_singleton_iff.mp hT])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT coeff_ne_zero_of_val_lem j => by simpa using linear_recurrence_prop_lem_102 S u (h_step_hyp_45128 T hT coeff_ne_zero_of_val_lem) (t := T.im) j
  have h_step_hyp_30336 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT coeff_ne_zero_of_val_lem j => (h_mem_hyp_2010 _).2 ⟨⟨hT, h_step_hyp_4800 T coeff_ne_zero_of_val_lem⟩, hsep T ⟨hT, h_step_hyp_4800 T coeff_ne_zero_of_val_lem⟩, witt_subspace_prop_of_mvpoly_poly_lem_138 T hT coeff_ne_zero_of_val_lem j⟩
  have h_step_hyp_62284 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT coeff_ne_zero_of_val_lem y hy => linear_recurrence_exists_lem_112 S u (h_step_hyp_45128 T hT coeff_ne_zero_of_val_lem) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT coeff_ne_zero_of_val_lem j j' h_step_hyp_38906 => linear_recurrence_eq_lem_14 S u (h_step_hyp_45128 T hT coeff_ne_zero_of_val_lem) h_step_hyp_38906
  have h_step_hyp_44982 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' coeff_ne_zero_of_val_lem j T hT => (cont_eq_lem_86 S u (h_step_hyp_45128 T (hP' hT) (coeff_ne_zero_of_val_lem T hT)) j).continuousWithinAt
  have h_step_hyp_9772 : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply linear_recurrence_mem_lem_140 hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have h_step_hyp_13308 : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h_mem_hyp_590 : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_cont_hyp_12 : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := h_step_hyp_9772 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_step_hyp_4800 T' (h_cont_hyp_12 T' hT').ne'⟩, h_cont_hyp_12⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_lt_hyp_214 : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_cont_hyp_12 : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := h_step_hyp_9772 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_step_hyp_4800 T' (h_cont_hyp_12 T' hT').ne⟩, h_cont_hyp_12⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_lt_hyp_502 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      IsLinearRecurrencePropPred S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := h_mem_hyp_590 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      h_step_hyp_44982 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => witt_subspace_prop_of_mvpoly_poly_lem_138 T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have h_lt_hyp_2212 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      IsLinearRecurrencePropPred S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := h_lt_hyp_214 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      h_step_hyp_44982 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => witt_subspace_prop_of_mvpoly_poly_lem_138 T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have val_fld_2826 : ∀ z ∈ E, ∃ q, IsLinearRecurrencePropPred S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨h_step_hyp_35344, h_step_hyp_62648⟩, hzs, hzr⟩ := (h_mem_hyp_2010 z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := h_step_hyp_62284 z.1 h_step_hyp_35344 hl.ne z.2 hzr
      have := h_lt_hyp_2212 z.1 h_step_hyp_35344 hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := h_step_hyp_62284 z.1 h_step_hyp_35344 hg.ne' z.2 hzr
      have := h_lt_hyp_502 z.1 h_step_hyp_35344 hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, matrix_linear_mem_lem_2216, h_ne_zero_hyp_186, hgr, -⟩ := cont_eventually_of_separable_lem hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨h_step_hyp_35344, h_step_hyp_62648⟩
    set ε := min ε₀ ε₁ with h_step_hyp_16728
    have hε : 0 < ε := lt_min hε₀ hε₁
    have h_le_hyp_5146 : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have h_subset_hyp_72 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have h_cont_hyp_146 : ContinuousOn g (ball z.1 ε) := matrix_linear_mem_lem_2216.mono h_subset_hyp_72
    have h_mem_hyp_2640 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (h_subset_hyp_72 hT)
    have h_mem_hyp_3376 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (h_le_hyp_5146 hT)
    set ArtinGaloisNs3102 : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set core_arithmetic_le_lem_1384 : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with h_mem_hyp_3310
    have h_mem_hyp_1328 : ArtinGaloisNs3102 ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have h_mem_hyp_3254 : core_arithmetic_le_lem_1384 ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have h_lt_hyp_1104 : β.re < ArtinGaloisNs3102.re := by simp only [hTR]; linarith
    have h_lt_hyp_2084 : core_arithmetic_le_lem_1384.re < β.re := by simp only [h_mem_hyp_3310]; linarith
    set h_abs_lt_hyp_36 := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set MatrixLinearNs2806 := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have h_step_hyp_6872 : IsPreconnected h_abs_lt_hyp_36 := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have h_step_hyp_61788 : IsPreconnected MatrixLinearNs2806 := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := h_step_hyp_62284 ArtinGaloisNs3102 (h_le_hyp_5146 h_mem_hyp_1328).1 h_lt_hyp_1104.ne' (g ArtinGaloisNs3102) (h_mem_hyp_2640 ArtinGaloisNs3102 h_mem_hyp_1328)
    obtain ⟨i, hi⟩ := h_step_hyp_62284 core_arithmetic_le_lem_1384 (h_le_hyp_5146 h_mem_hyp_3254).1 h_lt_hyp_2084.ne (g core_arithmetic_le_lem_1384) (h_mem_hyp_2640 core_arithmetic_le_lem_1384 h_mem_hyp_3254)
    have h_step_hyp_36754 : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) h_abs_lt_hyp_36 :=
      linear_recurrence_prop_of_cont_separable_lem_4 hP hk u h_step_hyp_6872 (fun T hT => h_mem_hyp_3376 T hT.1) (h_cont_hyp_146.mono inter_subset_left)
        (h_step_hyp_44982 _ (fun T hT => (h_le_hyp_5146 hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => h_mem_hyp_2640 T hT.1)
        (fun T hT => witt_subspace_prop_of_mvpoly_poly_lem_138 T (h_le_hyp_5146 hT.1).1 hT.2.ne' j) ⟨h_mem_hyp_1328, h_lt_hyp_1104⟩ hj.symm
    have h_eq_hyp_5380 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) MatrixLinearNs2806 :=
      linear_recurrence_prop_of_cont_separable_lem_4 hP hk u h_step_hyp_61788 (fun T hT => h_mem_hyp_3376 T hT.1) (h_cont_hyp_146.mono inter_subset_left)
        (h_step_hyp_44982 _ (fun T hT => (h_le_hyp_5146 hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => h_mem_hyp_2640 T hT.1)
        (fun T hT => witt_subspace_prop_of_mvpoly_poly_lem_138 T (h_le_hyp_5146 hT.1).1 hT.2.ne i) ⟨h_mem_hyp_3254, h_lt_hyp_2084⟩ hi.symm
    have h_ne_hyp_316 : z.1.im ≠ β.im := fun h' => h_step_hyp_62648 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have h_step_hyp_21568 : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re) →
        (∀ x ∈ Icc core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η core_arithmetic_le_lem_1384.re = g core_arithmetic_le_lem_1384 → η ArtinGaloisNs3102.re = g ArtinGaloisNs3102 := by
      intro η h_step_hyp_33820 h_norm_hyp_88 hη₁
      set CoreArithmeticNs1650 := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re
      have hHs : CoreArithmeticNs1650 ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [h_mem_hyp_3310] at this; linarith
      have h_ne_zero_hyp_124 : IsPreconnected CoreArithmeticNs1650 := isPreconnected_Icc.image _ (h_step_hyp_13308 _).continuousOn
      have h_zmod_eq_hyp_14 := linear_recurrence_prop_of_cont_separable_lem_4 hP hk u h_ne_zero_hyp_124 (fun T hT => h_mem_hyp_3376 T (hHs hT))
        (h_cont_hyp_146.mono hHs) (g₂ := fun T => η T.re)
        (h_step_hyp_33820.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => h_mem_hyp_2640 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact h_norm_hyp_88 x hx)
        (T₀ := core_arithmetic_le_lem_1384) ⟨core_arithmetic_le_lem_1384.re, left_mem_Icc.mpr (by simp only [h_mem_hyp_3310, hTR]; linarith), rfl⟩ hη₁.symm
      exact (h_zmod_eq_hyp_14 ⟨ArtinGaloisNs3102.re, right_mem_Icc.mpr (by simp only [h_mem_hyp_3310, hTR]; linarith), rfl⟩).symm
    have h_eq_hyp_7348 := (h_le_hyp_5146 h_mem_hyp_1328).1
    have h_eq_hyp_7492 := (h_le_hyp_5146 h_mem_hyp_3254).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne h_ne_hyp_316 with hlo | hhi
      · obtain ⟨h_step_hyp_14174, hM⟩ := linear_recurrence_eq_lem_814 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := core_arithmetic_le_lem_1384.re) (x₂ := ArtinGaloisNs3102.re)
          (t := z.1.im) (prod_prop_lem core_arithmetic_le_lem_1384 h_eq_hyp_7492).1.1.le h_lt_hyp_2084 h_lt_hyp_1104 (prod_prop_lem ArtinGaloisNs3102 h_eq_hyp_7348).1.2.le
          (prod_prop_lem z.1 h_step_hyp_35344).2.1.le hlo
        obtain ⟨η, h_step_hyp_33820, h_norm_hyp_88, hη₁, hη₂⟩ := S.cross u core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re z.1.im i h_step_hyp_14174
        have e1 : η ArtinGaloisNs3102.re = g ArtinGaloisNs3102 := h_step_hyp_21568 η h_step_hyp_33820 h_norm_hyp_88 (by rw [hη₁]; exact (h_eq_hyp_5380 ⟨h_mem_hyp_3254, h_lt_hyp_2084⟩).symm)
        have e2 : S.Y j (u, ArtinGaloisNs3102.re, ArtinGaloisNs3102.im) = S.Y (S.M u core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re z.1.im i) (u, ArtinGaloisNs3102.re, ArtinGaloisNs3102.im) :=
          (h_step_hyp_36754 ⟨h_mem_hyp_1328, h_lt_hyp_1104⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj ArtinGaloisNs3102 h_eq_hyp_7348 h_lt_hyp_1104.ne' _ _ e2, hM]
      · obtain ⟨h_step_hyp_14174, hM⟩ := linear_recurrence_eq_lem_780 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := core_arithmetic_le_lem_1384.re) (x₂ := ArtinGaloisNs3102.re)
          (t := z.1.im) (prod_prop_lem core_arithmetic_le_lem_1384 h_eq_hyp_7492).1.1.le h_lt_hyp_2084 h_lt_hyp_1104 (prod_prop_lem ArtinGaloisNs3102 h_eq_hyp_7348).1.2.le
          hhi (prod_prop_lem z.1 h_step_hyp_35344).2.2.le
        obtain ⟨η, h_step_hyp_33820, h_norm_hyp_88, hη₁, hη₂⟩ := S.cross u core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re z.1.im i h_step_hyp_14174
        have e1 : η ArtinGaloisNs3102.re = g ArtinGaloisNs3102 := h_step_hyp_21568 η h_step_hyp_33820 h_norm_hyp_88 (by rw [hη₁]; exact (h_eq_hyp_5380 ⟨h_mem_hyp_3254, h_lt_hyp_2084⟩).symm)
        have e2 : S.Y j (u, ArtinGaloisNs3102.re, ArtinGaloisNs3102.im) = S.Y (S.M u core_arithmetic_le_lem_1384.re ArtinGaloisNs3102.re z.1.im i) (u, ArtinGaloisNs3102.re, ArtinGaloisNs3102.im) :=
          (h_step_hyp_36754 ⟨h_mem_hyp_1328, h_lt_hyp_1104⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj ArtinGaloisNs3102 h_eq_hyp_7348 h_lt_hyp_1104.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, h_le_hyp_5146, g, h_cont_hyp_146, h_ne_zero_hyp_186, h_mem_hyp_2640, fun T hT hlt => ⟨j, h_step_hyp_36754 ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, h_eq_hyp_5380 ⟨hT, hlt⟩, hq.symm⟩⟩
  have val_fld_1674 : ∀ z ∈ E, ∀ q₁ q₂, IsLinearRecurrencePropPred S u a b h h' r β z q₁ → IsLinearRecurrencePropPred S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have h_zmod_eq_hyp_14 : EqOn g₁ g₂ (ball z.1 ε) :=
      linear_recurrence_prop_of_cont_separable_lem_4 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases h_le_hyp_302 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_lt_hyp_1010 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) h_lt_hyp_1010
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) h_lt_hyp_1010
      rw [hinj T (hB₁ (hs₁ hT)).1 h_lt_hyp_1010.ne' j₁ j₂ (e₁.symm.trans ((h_zmod_eq_hyp_14 hT).trans e₂))]
    · rw [not_le] at h_le_hyp_302
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_lt_hyp_1010 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) h_lt_hyp_1010
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) h_lt_hyp_1010
      rw [hinj T (hB₁ (hs₁ hT)).1 h_lt_hyp_1010.ne i₁ i₂ (e₁.symm.trans ((h_zmod_eq_hyp_14 hT).trans e₂))]
  have val_fld_2138 : ∀ z ∈ E, ∀ q, IsLinearRecurrencePropPred S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → IsLinearRecurrencePropPred S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, h_ne_zero_hyp_186, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (h_mem_hyp_2010 z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, h_ne_zero_hyp_810⟩ := cont_eventually_of_separable_lem hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have h_zmod_eq_hyp_14 : EqOn g g₀ (ball z.1 δ) :=
      linear_recurrence_prop_of_cont_separable_lem_4 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (h_ne_zero_hyp_186.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, h_ne_zero_hyp_810] with z' h_step_hyp_57892 h_step_hyp_49628 h_step_hyp_17724
    have h_step_hyp_30734 : z'.2 = g z'.1 := (h_step_hyp_49628 ((h_mem_hyp_2010 z').1 h_step_hyp_17724).2.2).trans (h_zmod_eq_hyp_14 h_step_hyp_57892).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp h_step_hyp_57892).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, h_step_hyp_30734.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (IsLinearRecurrencePropPred S u a b h h' r β z)
  have h_mem_hyp_2340 : ∀ z ∈ E, IsLinearRecurrencePropPred S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (val_fld_2826 z hz)
  have core_arithmetic_eq_of_poly_nat_deg_lem : ∀ z ∈ E, ∀ q, IsLinearRecurrencePropPred S u a b h h' r β z q → c z = q := fun z hz q hq =>
    val_fld_1674 z hz _ _ (h_mem_hyp_2340 z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (val_fld_2138 z hz _ (h_mem_hyp_2340 z hz)), self_mem_nhdsWithin]
      with w hw h_val_hyp_36
    exact core_arithmetic_eq_of_poly_nat_deg_lem w h_val_hyp_36 _ (hw h_val_hyp_36)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have h_step_hyp_24618 : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => h_step_hyp_30336 p h_step_hyp_24618 hpre.ne' j
  have h_step_hyp_24522 : ∀ j, c (base j) = Quot.mk _ j := fun j => core_arithmetic_eq_of_poly_nat_deg_lem _ (hbase j) _ (h_lt_hyp_502 p h_step_hyp_24618 hpre j)
  have core_arithmetic_exists_lem_630 : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    CoreArithmeticNs2042.combinatorics_graph_prop_lem_1188 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg prod_prop_lem hpre h_step_hyp_24618 ⟨1, by simpa using hij⟩
  have h_not_hyp_46 : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have h_lt_hyp_140 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have h_ne_zero_hyp_124 : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact linear_recurrence_mem_of_cont_lem h_ne_zero_hyp_124
      (h_step_hyp_44982 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => h_step_hyp_30336 T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨h_step_hyp_24618, hpre⟩
  have h_lt_hyp_1040 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set contDef_4 : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set core_arithmetic_exists_lem_564 : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with h_eq_hyp_7056
    have norm_le_lem_480 : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have h_mem_hyp_1560 : contDef_4 ∈ ball β r := linear_recurrence_mem_lem_140 hr.le (by simp only [hpL]; ring_nf; ring_nf at norm_le_lem_480; linarith)
    have h_mem_hyp_956 : core_arithmetic_exists_lem_564 ∈ ball β r := linear_recurrence_mem_lem_140 hr.le (by simp only [h_eq_hyp_7056]; ring_nf; ring_nf at norm_le_lem_480; linarith)
    have h_lt_hyp_734 : contDef_4.re < β.re := by show β.re - r / 2 < β.re; linarith
    have h_lt_hyp_816 : β.re < core_arithmetic_exists_lem_564.re := by show β.re < β.re + r / 2; linarith
    have h1 : (contDef_4, S.Y i (u, contDef_4.re, contDef_4.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have h_ne_zero_hyp_124 : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact linear_recurrence_mem_of_cont_lem h_ne_zero_hyp_124
        (h_step_hyp_44982 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => h_step_hyp_30336 T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨h_mem_hyp_1560, h_lt_hyp_734⟩
    obtain ⟨h_step_hyp_14174, hM⟩ := linear_recurrence_eq_lem_814 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := contDef_4.re) (x₂ := core_arithmetic_exists_lem_564.re)
      (t := β.im - r / 2) (prod_prop_lem contDef_4 h_mem_hyp_1560).1.1.le h_lt_hyp_734 h_lt_hyp_816 (prod_prop_lem core_arithmetic_exists_lem_564 h_mem_hyp_956).1.2.le
      (prod_prop_lem contDef_4 h_mem_hyp_1560).2.1.le (by linarith)
    obtain ⟨η, h_step_hyp_33820, h_norm_hyp_88, hη₁, hη₂⟩ := S.cross u contDef_4.re core_arithmetic_exists_lem_564.re (β.im - r / 2) i h_step_hyp_14174
    set CoreArithmeticNs1650 := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc contDef_4.re core_arithmetic_exists_lem_564.re
    have hHs : ∀ T ∈ CoreArithmeticNs1650, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨linear_recurrence_mem_lem_140 hr.le ?_, fun h_step_hyp_21112 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, h_eq_hyp_7056] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp h_step_hyp_21112)
        simp at this; linarith
    have h2 : (core_arithmetic_exists_lem_564, η core_arithmetic_exists_lem_564.re) ∈ connectedComponentIn E (contDef_4, η contDef_4.re) :=
      linear_recurrence_mem_of_cont_lem (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (h_step_hyp_13308 _).continuousOn)
        (h_step_hyp_33820.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (h_mem_hyp_2010 _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), h_norm_hyp_88 x hx⟩)
        ⟨contDef_4.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨core_arithmetic_exists_lem_564.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact h_not_hyp_46 h1 (h_not_hyp_46 h2 (h_lt_hyp_140 core_arithmetic_exists_lem_564 h_mem_hyp_956 h_lt_hyp_816 _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, matrix_linear_mem_lem_2216, h_ne_zero_hyp_186, hgr, hR, hL⟩ := val_fld_2826 z hz
    have h_eq_hyp_446 : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := linear_recurrence_mem_of_cont_lem (convex_ball z.1 ε).isPreconnected matrix_linear_mem_lem_2216
        (fun T hT => (h_mem_hyp_2010 _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [h_ne_zero_hyp_186] at this
    by_cases h_le_hyp_302 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_lt_hyp_1010 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT h_lt_hyp_1010
      have := h_eq_hyp_446 T hT
      rw [hj] at this
      exact ⟨j, h_not_hyp_46 this (h_lt_hyp_140 T (hB hT).1 h_lt_hyp_1010 j)⟩
    · rw [not_le] at h_le_hyp_302
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_lt_hyp_1010 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT h_lt_hyp_1010
      have := h_eq_hyp_446 T hT
      rw [hi] at this
      exact ⟨_, h_not_hyp_46 this (h_lt_hyp_1040 T (hB hT).1 h_lt_hyp_1010 i)⟩
  exact CoreArithmeticNs1962.card_eq_lem_278 c hloc base hbase h_step_hyp_24522 core_arithmetic_exists_lem_630 hcover

private theorem norm_eventually_lem {a b h h' : ℝ} {β : ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : β.re ∈ Ioo a b)
    (core_arithmetic_eq_of_has_deriv_lem : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨core_arithmetic_eq_of_has_deriv_lem_2.1, core_arithmetic_eq_of_has_deriv_lem_2.2⟩, core_arithmetic_eq_of_has_deriv_lem.1, core_arithmetic_eq_of_has_deriv_lem.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have matrix_linear_eq_zero_lem_508 := lt_min_iff.mp hm.2
  obtain ⟨h_step_hyp_62540, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨h_step_hyp_34306, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem linear_recurrence_eq_lem_770 : IsCoreArithmeticEqPred2568 := by
  intro hP hC k d S u a b h h' β hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [norm_eventually_lem core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem] with r ⟨hr, prod_prop_lem⟩
    exact card_eq_lem_574 hP hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg hr prod_prop_lem
  · filter_upwards [norm_eventually_lem core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem] with r ⟨hr, prod_prop_lem⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact CoreArithmeticNs2042.combinatorics_graph_prop_lem_614 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg prod_prop_lem hlt hT hj
    · exact CoreArithmeticNs2042.combinatorics_graph_prop_lem_1188 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg prod_prop_lem
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
