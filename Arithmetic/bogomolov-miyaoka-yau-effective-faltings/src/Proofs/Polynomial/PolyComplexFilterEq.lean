import Proofs.Polynomial.PolyComplexFilter

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779.AuxNs3501

open PolyComplexNs6

variable {k d : ℕ}

private theorem aux_eq_lem_1394 {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem complex_continuous_lem_3 (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem complex_continuous_lem_12 (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem complex_dist_mem_lem_5 {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (h_step_18803 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply dist_mem_of_complex_lem_9 hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem lt_of_complex_dist_lem_3 {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := lt_of_complex_dist_lem_4 hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, aux_sym_4074⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp aux_sym_4074
  linarith

private theorem aux_lem_33474 {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (aux_sym_5024 : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (aux_sym_5024 _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := aux_sym_5024 (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [aux_eq_lem_1394] at this
    exact hR.trans ih (hR.symm this)

private theorem dist_mem_of_complex_lem {u : AuxNs1909 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (aux_sym_8036 : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.aux_sym_5632 (ball β r \ {β}) := by
  refine ⟨⟨hT, aux_sym_8036⟩, ?_, hy⟩
  obtain ⟨aux_sym_8919, aux_sym_6739⟩ := aux_sym_903 T hT
  have := hreg T.re (Ioo_subset_Icc_self aux_sym_8919) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self aux_sym_6739, fun hi => aux_sym_8036 (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [aux_sym_8954] using this

private theorem dist_of_complex_lem_4 (S : Frame k d) {u : AuxNs1909 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (h_step_19072 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have h_step_21539 : y ∈ Icc a b := Ioo_subset_Icc_self (aux_sym_903 _ (h_step_19072 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, aux_sym_8954 u y t := fun t => hreg y h_step_21539 t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (complex_continuous_lem_12 y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (complex_continuous_lem_4 S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.aux_sym_5632 (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact dist_mem_of_complex_lem hreg aux_sym_903 (h_step_19072 τ hτ') (fun he => hy (congrArg Complex.re he)) (aux_lem_20329 S u hl i)
  exact mem_of_complex_continuous_lem hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem dist_of_complex_lem_2 (S : Frame k d) {u : AuxNs1909 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : aux_sym_7570 u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (h_step_19072 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, aux_sym_5102, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (complex_continuous_lem_3 τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.aux_sym_5632 (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact dist_mem_of_complex_lem hreg aux_sym_903 (h_step_19072 y hy) (fun he => hτ (congrArg Complex.im he)) (aux_sym_5102 y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    mem_of_complex_continuous_lem hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem dist_mem_of_complex_lem_4 (hC : auxDef_5234) (S : Frame k d)
    (u : AuxNs1909 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (aux_sym_8919 : β.re ∈ Ioo a b)
    (aux_sym_6739 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, aux_sym_1270, h_step_18803⟩ := lt_of_complex_dist_lem_3 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt aux_sym_1270
  have ht := abs_lt.mp aux_sym_1270
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => complex_dist_mem_lem_5 (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := aux_sym_903 _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := aux_sym_903 _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := eq_of_complex_lem_894 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := eq_of_complex_lem_850 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have h_step_16173 : x ≠ β.re := hx.ne
  have h_step_9202 : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.aux_sym_5632 (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_16173 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := dist_of_complex_lem_2 S hreg aux_sym_903 hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have aux_sym_7858 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_9202 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have aux_sym_755 := dist_of_complex_lem_2 S hreg aux_sym_903 hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, aux_eq_lem_1394] at aux_sym_755
    have aux_sym_6595 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_16173 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, aux_sym_7858, ← aux_sym_755, ← aux_sym_6595]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := aux_lem_33474 (R := fun i i' => connectedComponentIn (u.aux_sym_5632 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, aux_sym_8954 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl h_step_16173)
  rw [hR]
  exact mem_connectedComponentIn (dist_mem_of_complex_lem hreg aux_sym_903 hT (fun he => h_step_16173 (congrArg Complex.re he))
    (aux_lem_20329 S u hl j'))

theorem dist_mem_of_complex_lem_7 (hC : auxDef_5234) (S : Frame k d)
    (u : AuxNs1909 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (aux_sym_8919 : β.re ∈ Ioo a b)
    (aux_sym_6739 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → aux_sym_8954 u x t)
    (aux_sym_903 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, aux_sym_1270, h_step_18803⟩ := lt_of_complex_dist_lem_3 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt aux_sym_1270
  have ht := abs_lt.mp aux_sym_1270
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => complex_dist_mem_lem_5 (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := aux_sym_903 _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := aux_sym_903 _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := eq_of_complex_lem_894 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := eq_of_complex_lem_850 hC S u hk aux_sym_8919 aux_sym_6739 hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have h_step_16173 : x ≠ β.re := hx.ne'
  have h_step_22093 : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.aux_sym_5632 (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_16173 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := dist_of_complex_lem_2 S hreg aux_sym_903 hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, aux_eq_lem_1394] at e2
    have aux_sym_7858 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_22093 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have aux_sym_755 := dist_of_complex_lem_2 S hreg aux_sym_903 hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at aux_sym_755
    have aux_sym_6595 := dist_of_complex_lem_4 S hreg aux_sym_903 h_step_16173 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, aux_sym_7858, aux_sym_755, ← aux_sym_6595]
    rfl
  have hR := aux_lem_33474 (R := fun i i' => connectedComponentIn (u.aux_sym_5632 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.aux_sym_5632 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, aux_sym_8954 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl h_step_16173)
  rw [hR]
  exact mem_connectedComponentIn (dist_mem_of_complex_lem hreg aux_sym_903 hT (fun he => h_step_16173 (congrArg Complex.re he))
    (aux_lem_20329 S u hl j'))

end aux_sym_5167.aux_sym_7962.AuxNs5779.AuxNs3501
