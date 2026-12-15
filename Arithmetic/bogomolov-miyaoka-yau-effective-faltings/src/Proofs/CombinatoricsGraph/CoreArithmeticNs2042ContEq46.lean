import Proofs.LinearRecurrence.LinearRecurrenceRectanglRectangleLinearRecurrenceEq

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs2042

open LinearRecurrenceRectangleNs

variable {k d : ℕ}

private theorem cont_eq_lem_46 {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem combinatorics_graph_eq_of_cont_lem (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem combinatorics_graph_eq_of_cont_lem_4 (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem combinatorics_graph_mem_of_abs_lem {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (h_lt_hyp_750 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply linear_recurrence_mem_lem_140 hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem abs_exists_lem_416 {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := linear_recurrence_lt_lem_34 hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, det_eq_lem_132⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp det_eq_lem_132
  linarith

private theorem combinatorics_graph_prop_lem_1660 {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (core_arithmetic_exists_lem_630 : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (core_arithmetic_exists_lem_630 _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := core_arithmetic_exists_lem_630 (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [cont_eq_lem_46] at this
    exact hR.trans ih (hR.symm this)

private theorem combinatorics_graph_mem_lem_84 {u : Plane k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (coeff_ne_zero_of_val_lem : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) := by
  refine ⟨⟨hT, coeff_ne_zero_of_val_lem⟩, ?_, hy⟩
  obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := prod_prop_lem T hT
  have := hreg T.re (Ioo_subset_Icc_self core_arithmetic_eq_of_has_deriv_lem_2) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self core_arithmetic_eq_of_has_deriv_lem, fun hi => coeff_ne_zero_of_val_lem (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [MatrixLinearNs2330] using this

private theorem combinatorics_graph_eq_lem_3390 (S : Frame k d) {u : Plane k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (h_step_hyp_21568 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have h_mem_hyp_1730 : y ∈ Icc a b := Ioo_subset_Icc_self (prod_prop_lem _ (h_step_hyp_21568 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, MatrixLinearNs2330 u y t := fun t => hreg y h_mem_hyp_1730 t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (combinatorics_graph_eq_of_cont_lem_4 y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (cont_eq_lem_86 S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact combinatorics_graph_mem_lem_84 hreg prod_prop_lem (h_step_hyp_21568 τ hτ') (fun he => hy (congrArg Complex.re he)) (linear_recurrence_prop_lem_102 S u hl i)
  exact linear_recurrence_mem_of_cont_lem hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem combinatorics_graph_eq_lem_1248 (S : Frame k d) {u : Plane k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : ConvexMeasureNs1540 u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (h_step_hyp_21568 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, witt_subspace_prop_of_mvpoly_poly_lem_138, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (combinatorics_graph_eq_of_cont_lem τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact combinatorics_graph_mem_lem_84 hreg prod_prop_lem (h_step_hyp_21568 y hy) (fun he => hτ (congrArg Complex.im he)) (witt_subspace_prop_of_mvpoly_poly_lem_138 y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    linear_recurrence_mem_of_cont_lem hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem combinatorics_graph_prop_lem_614 (hC : IsLinearRecurrenceEventuallyPred4) (S : Frame k d)
    (u : Plane k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (core_arithmetic_eq_of_has_deriv_lem_2 : β.re ∈ Ioo a b)
    (core_arithmetic_eq_of_has_deriv_lem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, primeSpectrumIdealPrimeDef, h_lt_hyp_750⟩ := abs_exists_lem_416 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt primeSpectrumIdealPrimeDef
  have ht := abs_lt.mp primeSpectrumIdealPrimeDef
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => combinatorics_graph_mem_of_abs_lem (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := prod_prop_lem _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := prod_prop_lem _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := linear_recurrence_eq_lem_814 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := linear_recurrence_eq_lem_780 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have h_step_hyp_18298 : x ≠ β.re := hx.ne
  have h_ne_hyp_64 : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_step_hyp_18298 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := combinatorics_graph_eq_lem_1248 S hreg prod_prop_lem hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_ne_hyp_64 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have matrix_linear_eq_lem_662 := combinatorics_graph_eq_lem_1248 S hreg prod_prop_lem hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, cont_eq_lem_46] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_step_hyp_18298 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_8308]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := combinatorics_graph_prop_lem_1660 (R := fun i i' => connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, MatrixLinearNs2330 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl h_step_hyp_18298)
  rw [hR]
  exact mem_connectedComponentIn (combinatorics_graph_mem_lem_84 hreg prod_prop_lem hT (fun he => h_step_hyp_18298 (congrArg Complex.re he))
    (linear_recurrence_prop_lem_102 S u hl j'))

theorem combinatorics_graph_prop_lem_1188 (hC : IsLinearRecurrenceEventuallyPred4) (S : Frame k d)
    (u : Plane k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (core_arithmetic_eq_of_has_deriv_lem_2 : β.re ∈ Ioo a b)
    (core_arithmetic_eq_of_has_deriv_lem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → MatrixLinearNs2330 u x t)
    (prod_prop_lem : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, primeSpectrumIdealPrimeDef, h_lt_hyp_750⟩ := abs_exists_lem_416 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt primeSpectrumIdealPrimeDef
  have ht := abs_lt.mp primeSpectrumIdealPrimeDef
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => combinatorics_graph_mem_of_abs_lem (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := prod_prop_lem _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := prod_prop_lem _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := linear_recurrence_eq_lem_814 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := linear_recurrence_eq_lem_780 hC S u hk core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have h_step_hyp_18298 : x ≠ β.re := hx.ne'
  have h_ne_hyp_186 : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_step_hyp_18298 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := combinatorics_graph_eq_lem_1248 S hreg prod_prop_lem hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, cont_eq_lem_46] at e2
    have matrix_linear_eq_lem_9940 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_ne_hyp_186 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have matrix_linear_eq_lem_662 := combinatorics_graph_eq_lem_1248 S hreg prod_prop_lem hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at matrix_linear_eq_lem_662
    have matrix_linear_eq_lem_8308 := combinatorics_graph_eq_lem_3390 S hreg prod_prop_lem h_step_hyp_18298 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_8308]
    rfl
  have hR := combinatorics_graph_prop_lem_1660 (R := fun i i' => connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, MatrixLinearNs2330 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl h_step_hyp_18298)
  rw [hR]
  exact mem_connectedComponentIn (combinatorics_graph_mem_lem_84 hreg prod_prop_lem hT (fun he => h_step_hyp_18298 (congrArg Complex.re he))
    (linear_recurrence_prop_lem_102 S u hl j'))

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs2042
