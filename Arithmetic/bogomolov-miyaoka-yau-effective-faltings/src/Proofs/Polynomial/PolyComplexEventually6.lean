import Proofs.General.AuxLemmas957
import Proofs.Polynomial.PolyComplexTendstoEq
import Proofs.Polynomial.PolyComplexFilter
import Proofs.Polynomial.PolyComplexFilterEq
import Proofs.Topology.EventuallyNhdsFilterMem

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

open PolyComplexNs6 PolyComplexNs7

variable {k d : ℕ}

private def complexContinuousDistDef_2 (S : Frame k d) (u : AuxNs1909 k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem dist_card_eq_of_complex_lem (hP : aux_decl_857) (hC : auxDef_5234) (S : Frame k d)
    (u : AuxNs1909 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (aux_sym_8919 : β.re ∈ Ioo a b)
    (aux_sym_6739 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t) (hr : 0 < r)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.aux_sym_5632 (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.aux_sym_5632 (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have h_step_25907 : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have h_step_32804 : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (aux_sym_903 T hT).1
  have h_step_39849 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, aux_sym_8954 u T.re t :=
    fun T hT aux_sym_8036 t => hreg _ (h_step_32804 T hT) t (Or.inl aux_sym_8036)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, h_step_49283⟩
    have aux_sym_6598 : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases h_step_2675 : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (aux_sym_903 T hT).2, fun h_step_48710 => h_step_49283 (Complex.ext h_step_2675 h_step_48710)⟩
      · exact Or.inl h_step_2675
    simpa [aux_sym_8954] using hreg _ (h_step_32804 T hT) T.im aux_sym_6598
  have h_step_4211 : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T aux_sym_8036 hT => aux_sym_8036 (by rw [mem_singleton_iff.mp hT])
  have aux_sym_5102 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT aux_sym_8036 j => by simpa using aux_lem_20329 S u (h_step_39849 T hT aux_sym_8036) (t := T.im) j
  have h_step_26774 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT aux_sym_8036 j => (h_step_25907 _).2 ⟨⟨hT, h_step_4211 T aux_sym_8036⟩, hsep T ⟨hT, h_step_4211 T aux_sym_8036⟩, aux_sym_5102 T hT aux_sym_8036 j⟩
  have h_step_55146 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT aux_sym_8036 y hy => eq_of_complex_lem_917 S u (h_step_39849 T hT aux_sym_8036) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT aux_sym_8036 j j' h_step_34372 => aux_eq_lem_409 S u (h_step_39849 T hT aux_sym_8036) h_step_34372
  have h_step_39715 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' aux_sym_8036 j T hT => (complex_continuous_lem_4 S u (h_step_39849 T (hP' hT) (aux_sym_8036 T hT)) j).continuousWithinAt
  have h_step_8594 : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply dist_mem_of_complex_lem_9 hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have h_step_11738 : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h_step_7363 : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_step_2675 : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := h_step_8594 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_step_4211 T' (h_step_2675 T' hT').ne'⟩, h_step_2675⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_step_5599 : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have h_step_2675 : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := h_step_8594 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_step_4211 T' (h_step_2675 T' hT').ne⟩, h_step_2675⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_step_13055 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      complexContinuousDistDef_2 S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := h_step_7363 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      h_step_39715 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => aux_sym_5102 T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have h_step_54090 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      complexContinuousDistDef_2 S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := h_step_5599 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      h_step_39715 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => aux_sym_5102 T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have aux_sym_4735 : ∀ z ∈ E, ∃ q, complexContinuousDistDef_2 S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨h_step_31160, h_step_55463⟩, hzs, hzr⟩ := (h_step_25907 z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := h_step_55146 z.1 h_step_31160 hl.ne z.2 hzr
      have := h_step_54090 z.1 h_step_31160 hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := h_step_55146 z.1 h_step_31160 hg.ne' z.2 hzr
      have := h_step_13055 z.1 h_step_31160 hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, aux_sym_8786, h_step_5611, hgr, -⟩ := complex_lem_281 hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨h_step_31160, h_step_55463⟩
    set ε := min ε₀ ε₁ with h_step_14735
    have hε : 0 < ε := lt_min hε₀ hε₁
    have h_step_18480 : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have h_step_12314 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have h_step_31898 : ContinuousOn g (ball z.1 ε) := aux_sym_8786.mono h_step_12314
    have h_step_33994 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (h_step_12314 hT)
    have h_step_43929 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (h_step_18480 hT)
    set aux_sym_10769 : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set aux_sym_2321 : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with h_step_43054
    have h_step_16149 : aux_sym_10769 ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have h_step_42141 : aux_sym_2321 ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have h_step_27372 : β.re < aux_sym_10769.re := by simp only [hTR]; linarith
    have h_step_50215 : aux_sym_2321.re < β.re := by simp only [h_step_43054]; linarith
    set h_step_52340 := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set aux_sym_10518 := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have h_step_6007 : IsPreconnected h_step_52340 := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have h_step_54674 : IsPreconnected aux_sym_10518 := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := h_step_55146 aux_sym_10769 (h_step_18480 h_step_16149).1 h_step_27372.ne' (g aux_sym_10769) (h_step_33994 aux_sym_10769 h_step_16149)
    obtain ⟨i, hi⟩ := h_step_55146 aux_sym_2321 (h_step_18480 h_step_42141).1 h_step_50215.ne (g aux_sym_2321) (h_step_33994 aux_sym_2321 h_step_42141)
    have h_step_32443 : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) h_step_52340 :=
      of_complex_continuous_lem_13 hP hk u h_step_6007 (fun T hT => h_step_43929 T hT.1) (h_step_31898.mono inter_subset_left)
        (h_step_39715 _ (fun T hT => (h_step_18480 hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => h_step_33994 T hT.1)
        (fun T hT => aux_sym_5102 T (h_step_18480 hT.1).1 hT.2.ne' j) ⟨h_step_16149, h_step_27372⟩ hj.symm
    have h_step_30974 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) aux_sym_10518 :=
      of_complex_continuous_lem_13 hP hk u h_step_54674 (fun T hT => h_step_43929 T hT.1) (h_step_31898.mono inter_subset_left)
        (h_step_39715 _ (fun T hT => (h_step_18480 hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => h_step_33994 T hT.1)
        (fun T hT => aux_sym_5102 T (h_step_18480 hT.1).1 hT.2.ne i) ⟨h_step_42141, h_step_50215⟩ hi.symm
    have h_step_39120 : z.1.im ≠ β.im := fun h' => h_step_55463 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have h_step_19072 : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc aux_sym_2321.re aux_sym_10769.re) →
        (∀ x ∈ Icc aux_sym_2321.re aux_sym_10769.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η aux_sym_2321.re = g aux_sym_2321 → η aux_sym_10769.re = g aux_sym_10769 := by
      intro η h_step_29796 h_step_29127 hη₁
      set aux_sym_4240 := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc aux_sym_2321.re aux_sym_10769.re
      have hHs : aux_sym_4240 ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [h_step_43054] at this; linarith
      have h_step_3871 : IsPreconnected aux_sym_4240 := isPreconnected_Icc.image _ (h_step_11738 _).continuousOn
      have h_step_12015 := of_complex_continuous_lem_13 hP hk u h_step_3871 (fun T hT => h_step_43929 T (hHs hT))
        (h_step_31898.mono hHs) (g₂ := fun T => η T.re)
        (h_step_29796.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => h_step_33994 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact h_step_29127 x hx)
        (T₀ := aux_sym_2321) ⟨aux_sym_2321.re, left_mem_Icc.mpr (by simp only [h_step_43054, hTR]; linarith), rfl⟩ hη₁.symm
      exact (h_step_12015 ⟨aux_sym_10769.re, right_mem_Icc.mpr (by simp only [h_step_43054, hTR]; linarith), rfl⟩).symm
    have h_step_42060 := (h_step_18480 h_step_16149).1
    have h_step_42938 := (h_step_18480 h_step_42141).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne h_step_39120 with hlo | hhi
      · obtain ⟨h_step_12497, hM⟩ := eq_of_complex_lem_894 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := aux_sym_2321.re) (x₂ := aux_sym_10769.re)
          (t := z.1.im) (aux_sym_903 aux_sym_2321 h_step_42938).1.1.le h_step_50215 h_step_27372 (aux_sym_903 aux_sym_10769 h_step_42060).1.2.le
          (aux_sym_903 z.1 h_step_31160).2.1.le hlo
        obtain ⟨η, h_step_29796, h_step_29127, hη₁, hη₂⟩ := S.cross u aux_sym_2321.re aux_sym_10769.re z.1.im i h_step_12497
        have e1 : η aux_sym_10769.re = g aux_sym_10769 := h_step_19072 η h_step_29796 h_step_29127 (by rw [hη₁]; exact (h_step_30974 ⟨h_step_42141, h_step_50215⟩).symm)
        have e2 : S.Y j (u, aux_sym_10769.re, aux_sym_10769.im) = S.Y (S.M u aux_sym_2321.re aux_sym_10769.re z.1.im i) (u, aux_sym_10769.re, aux_sym_10769.im) :=
          (h_step_32443 ⟨h_step_16149, h_step_27372⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj aux_sym_10769 h_step_42060 h_step_27372.ne' _ _ e2, hM]
      · obtain ⟨h_step_12497, hM⟩ := eq_of_complex_lem_850 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := aux_sym_2321.re) (x₂ := aux_sym_10769.re)
          (t := z.1.im) (aux_sym_903 aux_sym_2321 h_step_42938).1.1.le h_step_50215 h_step_27372 (aux_sym_903 aux_sym_10769 h_step_42060).1.2.le
          hhi (aux_sym_903 z.1 h_step_31160).2.2.le
        obtain ⟨η, h_step_29796, h_step_29127, hη₁, hη₂⟩ := S.cross u aux_sym_2321.re aux_sym_10769.re z.1.im i h_step_12497
        have e1 : η aux_sym_10769.re = g aux_sym_10769 := h_step_19072 η h_step_29796 h_step_29127 (by rw [hη₁]; exact (h_step_30974 ⟨h_step_42141, h_step_50215⟩).symm)
        have e2 : S.Y j (u, aux_sym_10769.re, aux_sym_10769.im) = S.Y (S.M u aux_sym_2321.re aux_sym_10769.re z.1.im i) (u, aux_sym_10769.re, aux_sym_10769.im) :=
          (h_step_32443 ⟨h_step_16149, h_step_27372⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj aux_sym_10769 h_step_42060 h_step_27372.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, h_step_18480, g, h_step_31898, h_step_5611, h_step_33994, fun T hT hlt => ⟨j, h_step_32443 ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, h_step_30974 ⟨hT, hlt⟩, hq.symm⟩⟩
  have aux_sym_2947 : ∀ z ∈ E, ∀ q₁ q₂, complexContinuousDistDef_2 S u a b h h' r β z q₁ → complexContinuousDistDef_2 S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have h_step_12015 : EqOn g₁ g₂ (ball z.1 ε) :=
      of_complex_continuous_lem_13 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases h_step_1090 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_step_25449 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) h_step_25449
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) h_step_25449
      rw [hinj T (hB₁ (hs₁ hT)).1 h_step_25449.ne' j₁ j₂ (e₁.symm.trans ((h_step_12015 hT).trans e₂))]
    · rw [not_le] at h_step_1090
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_step_25449 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) h_step_25449
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) h_step_25449
      rw [hinj T (hB₁ (hs₁ hT)).1 h_step_25449.ne i₁ i₂ (e₁.symm.trans ((h_step_12015 hT).trans e₂))]
  have aux_sym_3652 : ∀ z ∈ E, ∀ q, complexContinuousDistDef_2 S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → complexContinuousDistDef_2 S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, h_step_5611, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (h_step_25907 z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, h_step_22970⟩ := complex_lem_281 hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have h_step_12015 : EqOn g g₀ (ball z.1 δ) :=
      of_complex_continuous_lem_13 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (h_step_5611.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, h_step_22970] with z' h_step_51233 h_step_43936 h_step_15624
    have h_step_27131 : z'.2 = g z'.1 := (h_step_43936 ((h_step_25907 z').1 h_step_15624).2.2).trans (h_step_12015 h_step_51233).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp h_step_51233).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, h_step_27131.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (complexContinuousDistDef_2 S u a b h h' r β z)
  have h_step_30480 : ∀ z ∈ E, complexContinuousDistDef_2 S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (aux_sym_4735 z hz)
  have aux_sym_7095 : ∀ z ∈ E, ∀ q, complexContinuousDistDef_2 S u a b h h' r β z q → c z = q := fun z hz q hq =>
    aux_sym_2947 z hz _ _ (h_step_30480 z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (aux_sym_3652 z hz _ (h_step_30480 z hz)), self_mem_nhdsWithin]
      with w hw h_step_5862
    exact aux_sym_7095 w h_step_5862 _ (hw h_step_5862)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have h_step_21788 : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => h_step_26774 p h_step_21788 hpre.ne' j
  have h_step_21712 : ∀ j, c (base j) = Quot.mk _ j := fun j => aux_sym_7095 _ (hbase j) _ (h_step_13055 p h_step_21788 hpre j)
  have aux_sym_5024 : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    AuxNs3501.dist_mem_of_complex_lem_7 hC S u hk aux_sym_8919 aux_sym_6739 hreg aux_sym_903 hpre h_step_21788 ⟨1, by simpa using hij⟩
  have h_step_11660 : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have h_step_3549 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have h_step_3871 : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact mem_of_complex_continuous_lem h_step_3871
      (h_step_39715 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => h_step_26774 T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨h_step_21788, hpre⟩
  have h_step_25929 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set aux_sym_1102 : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set aux_sym_4631 : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with h_step_40546
    have aux_sym_4352 : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have h_step_19449 : aux_sym_1102 ∈ ball β r := dist_mem_of_complex_lem_9 hr.le (by simp only [hpL]; ring_nf; ring_nf at aux_sym_4352; linarith)
    have h_step_11810 : aux_sym_4631 ∈ ball β r := dist_mem_of_complex_lem_9 hr.le (by simp only [h_step_40546]; ring_nf; ring_nf at aux_sym_4352; linarith)
    have h_step_18605 : aux_sym_1102.re < β.re := by show β.re - r / 2 < β.re; linarith
    have h_step_20531 : β.re < aux_sym_4631.re := by show β.re < β.re + r / 2; linarith
    have h1 : (aux_sym_1102, S.Y i (u, aux_sym_1102.re, aux_sym_1102.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have h_step_3871 : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact mem_of_complex_continuous_lem h_step_3871
        (h_step_39715 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => h_step_26774 T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨h_step_19449, h_step_18605⟩
    obtain ⟨h_step_12497, hM⟩ := eq_of_complex_lem_894 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := aux_sym_1102.re) (x₂ := aux_sym_4631.re)
      (t := β.im - r / 2) (aux_sym_903 aux_sym_1102 h_step_19449).1.1.le h_step_18605 h_step_20531 (aux_sym_903 aux_sym_4631 h_step_11810).1.2.le
      (aux_sym_903 aux_sym_1102 h_step_19449).2.1.le (by linarith)
    obtain ⟨η, h_step_29796, h_step_29127, hη₁, hη₂⟩ := S.cross u aux_sym_1102.re aux_sym_4631.re (β.im - r / 2) i h_step_12497
    set aux_sym_4240 := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc aux_sym_1102.re aux_sym_4631.re
    have hHs : ∀ T ∈ aux_sym_4240, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨dist_mem_of_complex_lem_9 hr.le ?_, fun h_step_18680 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, h_step_40546] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp h_step_18680)
        simp at this; linarith
    have h2 : (aux_sym_4631, η aux_sym_4631.re) ∈ connectedComponentIn E (aux_sym_1102, η aux_sym_1102.re) :=
      mem_of_complex_continuous_lem (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (h_step_11738 _).continuousOn)
        (h_step_29796.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (h_step_25907 _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), h_step_29127 x hx⟩)
        ⟨aux_sym_1102.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨aux_sym_4631.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact h_step_11660 h1 (h_step_11660 h2 (h_step_3549 aux_sym_4631 h_step_11810 h_step_20531 _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, aux_sym_8786, h_step_5611, hgr, hR, hL⟩ := aux_sym_4735 z hz
    have h_step_2856 : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := mem_of_complex_continuous_lem (convex_ball z.1 ε).isPreconnected aux_sym_8786
        (fun T hT => (h_step_25907 _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [h_step_5611] at this
    by_cases h_step_1090 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have h_step_25449 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT h_step_25449
      have := h_step_2856 T hT
      rw [hj] at this
      exact ⟨j, h_step_11660 this (h_step_3549 T (hB hT).1 h_step_25449 j)⟩
    · rw [not_le] at h_step_1090
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have h_step_25449 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT h_step_25449
      have := h_step_2856 T hT
      rw [hi] at this
      exact ⟨_, h_step_11660 this (h_step_25929 T (hB hT).1 h_step_25449 i)⟩
  exact EventuallyNhdsNs.card_eq_of_eventually_nhds_lem c hloc base hbase h_step_21712 aux_sym_5024 hcover

private theorem eventually_nhds_of_complex_lem {a b h h' : ℝ} {β : ℂ} (aux_sym_8919 : β.re ∈ Ioo a b)
    (aux_sym_6739 : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨aux_sym_8919.1, aux_sym_8919.2⟩, aux_sym_6739.1, aux_sym_6739.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have aux_sym_3668 := lt_min_iff.mp hm.2
  obtain ⟨h_step_55372, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨h_step_30231, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem aux_lem_25437 : auxDef_12033 := by
  intro hP hC k d S u a b h h' β hk aux_sym_8919 aux_sym_6739 hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_nhds_of_complex_lem aux_sym_8919 aux_sym_6739] with r ⟨hr, aux_sym_903⟩
    exact dist_card_eq_of_complex_lem hP hC S u hk aux_sym_8919 aux_sym_6739 hreg hr aux_sym_903
  · filter_upwards [eventually_nhds_of_complex_lem aux_sym_8919 aux_sym_6739] with r ⟨hr, aux_sym_903⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact AuxNs3501.dist_mem_of_complex_lem_4 hC S u hk aux_sym_8919 aux_sym_6739 hreg aux_sym_903 hlt hT hj
    · exact AuxNs3501.dist_mem_of_complex_lem_7 hC S u hk aux_sym_8919 aux_sym_6739 hreg aux_sym_903
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end aux_sym_5167.aux_sym_7962.AuxNs5779
