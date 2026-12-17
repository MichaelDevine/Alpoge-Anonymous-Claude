import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core

private lemma of_complex_option_lem_5 (β : Option ℂ) (e : ℕ) : MeromorphicAt (complexOptionDef_17 β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [complexOptionDef_17])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [complexOptionDef_17])

private lemma complex_eventually_ne_of_option_lem (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), complexOptionDef_17 β e s ≠ c := by
  have aux_sym_5406 : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have aux_sym_8036 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have h_step_41736 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp aux_sym_5406).eventually (gt_mem_nhds (by positivity))
    filter_upwards [aux_sym_8036, h_step_41736] with s hs aux_sym_4595 h
    simp only [complexOptionDef_17, Option.elim] at h
    have aux_sym_7598 : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero aux_sym_7598 h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at aux_sym_4595
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at aux_sym_4595
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [aux_sym_8036] with s hs h
      simp only [complexOptionDef_17, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have h_step_41736 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp aux_sym_5406).eventually (gt_mem_nhds hpos)
      filter_upwards [h_step_41736] with s aux_sym_4595 h
      simp only [complexOptionDef_17, Option.elim] at h
      rw [← h, add_sub_cancel_left] at aux_sym_4595
      exact lt_irrefl _ aux_sym_4595

private lemma complex_eventually_ne_lem_4 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 aux_sym_4074
  exact ⟨hs1, aux_sym_4074⟩

private lemma of_complex_lem_389 {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : complexEventuallyNhdsDef_13 σ κ a)
    (hθ : complexEventuallyNhdsDef_13 σ θ t) : complexEventuallyNhdsDef_13 σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma aux_le_lem_8754 (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem aux_lem_7339 : auxDef_1426 := by
  intro l aux_sym_10896 X _ C κ θ m hC hκ hθ hm h_step_26621 h_step_42243
  obtain ⟨k, β, e, σ, r, hE⟩ := l.aux_sym_1207 X C hC
  obtain ⟨hr, -, h_step_53596, -⟩ := id hE
  obtain ⟨-, -, hInt, h_step_32598, h_step_28045, -, -⟩ := l.fld_1389 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_step_3574, -, -, h_step_25960⟩ := l.aux_sym_11016 1 X C hC
  obtain ⟨h_step_5157, -, -, -, h_step_43315⟩ := l.degree X C hC
  have h_step_23681 : C.AuxNs627 κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_step_21435 := (h_step_25960 κ h_step_23681).1
  have h_step_53260 := (h_step_25960 θ hθ).1
  choose h_step_1952 h_step_39699 using fun i => hInt κ i hκ
  choose h_step_27163 h_step_18368 using fun i => h_step_32598 θ i hθ
  have aux_sym_7472 : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 (e i) r := fun i =>
    complex_eventually_ne_lem_4 (h_step_53596 i).1 hr
  have h_step_38998 : ∀ i, C.auxDef_9398 (σ i) := by
    intro i
    have hopen : IsOpen (complexNormDef_42 (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [aux_sym_7472 i] with s hs
      exact ⟨(h_step_53596 i).2.2.1.continuousAt (hopen.mem_nhds hs), ((h_step_53596 i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (of_complex_option_lem_5 (β i) (e i)).congr ?_
      filter_upwards [aux_sym_7472 i] with s hs
      exact ((h_step_53596 i).2.2.2 s hs).2.symm
  have h_step_37850 : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [aux_sym_7472 i, complex_eventually_ne_of_option_lem (β i) (h_step_53596 i).1 (ξ 0)] with s hs aux_sym_8036 h
    exact aux_sym_8036 (by rw [← ((h_step_53596 i).2.2.2 s hs).2, h])
  have h_step_42265 : ∀ i, h_step_27163 i = 0 ∨ h_step_27163 i ≤ -m := fun i => h_step_26621 (σ i) (h_step_27163 i) (h_step_38998 i) (h_step_37850 i) (h_step_18368 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := h_step_21435.sub (h_step_53260.div_const m)
  have hmo := (aux_sym_10896.aux_sym_1299 X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (h_step_1952 i : ℝ) - h_step_27163 i / m) (fun i => of_complex_lem_389 (σ i) m (h_step_39699 i) (h_step_18368 i))
  have hlt := hmo.mp h_step_42243
  have aux_sym_5024 : ∀ i, 2 * h_step_27163 i / m ≤ (h_step_1952 i : ℝ) + AuxNs20.complexOptionDef_10 (β i) (e i) := fun i =>
    aux_le_lem_8754 _ _ hm (h_step_42265 i) (hlt i)
  have h_step_21545 : C.aux_sym_327 κ = -∑ i, (h_step_1952 i : ℝ) := h_step_5157 _ _ (h_step_28045 κ (fun i => (h_step_1952 i : ℝ)) h_step_21435 h_step_39699)
  have h_step_53478 : C.aux_sym_327 θ = -∑ i, h_step_27163 i := h_step_5157 _ _ (h_step_28045 θ h_step_27163 h_step_53260 h_step_18368)
  have hg := aux_sym_10896.aux_sym_1828 X C k β e σ r 0 1 hC hE h_step_3574 le_rfl
  have d0 : C.aux_sym_327 0 = 0 := by
    have := (h_step_43315 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => aux_sym_5024 i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold aux_sym_2191.aux_sym_2928
  rw [h_step_21545, h_step_53478]
  push_cast
  have e2 : (2 * -∑ i, h_step_27163 i) / m = -((2 * ∑ i, h_step_27163 i) / m) := by ring
  rw [e2]
  linarith

end aux_sym_5167.aux_sym_7962.Core
