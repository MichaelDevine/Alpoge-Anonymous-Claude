import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves
import Proofs.LinearRecurrence.LinearRecurrenceNs144NatDegLt

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs.CombinatoricsGraphFrameNs
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.LinearRecurrenceNs140 Complex

variable {k d n : ℕ}

private lemma prod_eq_of_nat_deg_lem_4 {m : ℕ} {p : ℂ[X]} (h_step_hyp_18768 : p.Monic) (IsPolyCoeffNatDegLePred6 : p.natDegree = m) :
    ∃ y : Fin m → ℂ, p = ∏ i, (X - C (y i)) := by
  have hcard : p.roots.toList.length = m := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, IsPolyCoeffNatDegLePred6]
  refine ⟨fun i => p.roots.toList[(i : ℕ)]'(by rw [hcard]; exact i.2), ?_⟩
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_hyp_18768
    IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← h1, ← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe,
    ← Fin.prod_univ_getElem]
  rw [← Fin.prod_congr' _ (by simp [hcard] : m = _)]
  simp [List.getElem_map]

theorem card_dvd_lem {P : ℂ → Prop} (hP : {z | P z}.Finite) :
    ∃ ρ > 0, ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z' := by
  have hE : {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2}.Finite :=
    (hP.prod hP).subset fun q hq => ⟨hq.1, hq.2.1⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q ∈ {q : ℂ × ℂ | P q.1 ∧ P q.2 ∧ q.1 ≠ q.2},
      3 * ρ ≤ dist q.1 q.2 := by
    refine (Filter.eventually_all_finite hE).2 fun q hq => ?_
    have hpos : 0 < dist q.1 q.2 / 3 := by
      have := dist_pos.2 hq.2.2
      positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ
    linarith [hρ.2]
  obtain ⟨ρ, hρ, h_lt_hyp_894⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
  exact ⟨ρ, h_lt_hyp_894, fun z z' hz hz' coeff_ne_zero_of_val_lem => hρ (z, z') ⟨hz, hz', coeff_ne_zero_of_val_lem⟩⟩

private lemma combinatorics_graph_lt_of_cont_lem {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (h_step_hyp_47996 : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) (h : dist (γ x) z < ρ) :
    dist (γ y) z < ρ := by
  set V : Set ℂ := ⋃ z' ∈ {z' | P z' ∧ z' ≠ z}, ball z' ρ with h_step_hyp_56340
  have hV : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hUV : Disjoint (ball z ρ) V := by
    rw [Set.disjoint_left]
    intro Y h_eq_hyp_98 h_step_hyp_15554
    rw [h_step_hyp_56340, mem_iUnion₂] at h_step_hyp_15554
    obtain ⟨z', ⟨hz', coeff_ne_zero_of_val_lem⟩, hY'⟩ := h_step_hyp_15554
    have h1 := hsep z' z hz' hz coeff_ne_zero_of_val_lem
    have h2 : dist z' z ≤ dist Y z' + dist Y z := dist_triangle_left z' z Y
    rw [mem_ball] at h_eq_hyp_98 hY'
    linarith [dist_nonneg (x := Y) (y := z)]
  have hcover : γ '' s ⊆ ball z ρ ∪ V := by
    rintro _ ⟨x', hx', rfl⟩
    obtain ⟨z', hz', hd⟩ := h_step_hyp_47996 x' hx'
    by_cases he : z' = z
    · exact Or.inl (mem_ball.2 (he ▸ hd))
    · exact Or.inr (mem_biUnion (x := z') ⟨hz', he⟩ (mem_ball.2 hd))
  rcases (hs.image γ hγ).subset_or_subset isOpen_ball hV hUV hcover with hsub | hsub
  · exact mem_ball.1 (hsub ⟨y, hy, rfl⟩)
  · exact absurd (hsub ⟨x, hx, rfl⟩) (Set.disjoint_left.1 hUV (mem_ball.2 h))

theorem combinatorics_graph_exists_lem_114 (h_mem_hyp_1210 : IsAnalyticNatDegNormEventuallyPred) (hk : 0 < k) (p₀ : Plane k d) (β₀ : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ w : Plane k d × ℂ in 𝓝 (p₀, β₀), ∀ Y, (w.1.F w.2).IsRoot Y →
      ∃ z, (p₀.F β₀).IsRoot z ∧ dist Y z < ρ := by
  set cf : Plane k d × ℂ → Fin k → ℂ := fun w i => (w.1.F w.2).coeff i with hcf
  have hF : ∀ w : Plane k d × ℂ, w.1.F w.2 = coeff_le_lem_2 (cf w) := by
    intro w
    obtain ⟨hm, hd⟩ := LinearRecurrenceNs144.nat_deg_lt_lem_42 hk w.1 w.2
    conv_lhs => rw [hm.as_sum, hd]
    simp only [coeff_le_lem_2, hcf]
    rw [Fin.sum_univ_eq_sum_range (fun i => C ((w.1.F w.2).coeff i) * X ^ i)]
  have hcont : Continuous cf := by
    refine continuous_pi fun i => ?_
    simp only [hcf, Plane.F, coeff_add, coeff_sub, coeff_X_pow, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    refine (continuous_const.sub (Continuous.if_const _ (by fun_prop) continuous_const)).add
      (continuous_finsetSum _ fun p _ => Continuous.if_const _ (by fun_prop) continuous_const)
  obtain ⟨h_step_hyp_18768, IsPolyCoeffNatDegLePred6, -, -, h_step_hyp_47996⟩ := h_mem_hyp_1210 k (cf (p₀, β₀))
  obtain ⟨y, hy⟩ := prod_eq_of_nat_deg_lem_4 h_step_hyp_18768 IsPolyCoeffNatDegLePred6
  filter_upwards [(hcont.tendsto (p₀, β₀)).eventually (h_step_hyp_47996 y hy ρ hρ)] with w ⟨y', hy', hdist⟩ Y hY
  rw [hF w, hy', IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hY
  obtain ⟨j, -, hj⟩ := hY
  have h_le_hyp_9088 : Y = y' j := by simpa [sub_eq_zero] using hj
  refine ⟨y j, ?_, ?_⟩
  · have h0 := hF (p₀, β₀)
    simp only at h0
    rw [h0, hy, IsRoot, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨j, Finset.mem_univ _, by simp⟩
  · rw [h_le_hyp_9088, dist_eq_norm]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hdist

private lemma combinatorics_graph_mem_of_abs_lem {β₀ : ℂ} {r x h : ℝ} (hr : 0 < r) (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2))
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) : (⟨x, h⟩ : ℂ) ∈ ball β₀ r := by
  rw [mem_ball, Complex.dist_eq]
  have h2 : ‖(⟨x, h⟩ : ℂ) - β₀‖ ^ 2 < r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2),
      mul_nonneg (sub_nonneg.2 hh.1) (sub_nonneg.2 hh.2)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 h2

private lemma combinatorics_graph_prop_of_abs_lem_44 {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.re - β₀.re|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.re - β₀.re| := by linarith
    _ = |(T - β₀).re| := by rw [Complex.sub_re]
    _ ≤ ‖T - β₀‖ := Complex.abs_re_le_norm _

private lemma combinatorics_graph_prop_of_abs_lem_26 {β₀ T : ℂ} {r : ℝ} (hr : 0 < r) (h : r / 2 ≤ |T.im - β₀.im|) :
    T ∉ ball β₀ (r / 4) := by
  rw [mem_ball, Complex.dist_eq, not_lt]
  calc r / 4 ≤ |T.im - β₀.im| := by linarith
    _ = |(T - β₀).im| := by rw [Complex.sub_im]
    _ ≤ ‖T - β₀‖ := Complex.abs_im_le_norm _

private lemma linear_recurrence_prop_lem_102 (S : Frame k d) (w : Plane k d) {x : ℝ} (hxl : ∀ τ, MatrixLinearNs2330 w x τ) (τ : ℝ)
    (j : Fin k) : (w.F ⟨x, τ⟩).IsRoot (S.Y j (w, x, τ)) := by
  have hy := (S.line w x τ hxl).1.mapsTo (mem_univ j)
  have := (Polynomial.mem_rootSet.mp hy).2
  simpa [Polynomial.aeval_def, Polynomial.IsRoot] using this

private lemma combinatorics_graph_iff_of_cont_lem {X : Type*} [TopologicalSpace X] {P : ℂ → Prop} {ρ : ℝ}
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z') {s : Set X} (hs : IsPreconnected s)
    {γ : X → ℂ} (hγ : ContinuousOn γ s) (h_step_hyp_47996 : ∀ x ∈ s, ∃ z, P z ∧ dist (γ x) z < ρ)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {z : ℂ} (hz : P z) : dist (γ x) z < ρ ↔ dist (γ y) z < ρ :=
  ⟨combinatorics_graph_lt_of_cont_lem hsep hs hγ h_step_hyp_47996 hx hy hz, combinatorics_graph_lt_of_cont_lem hsep hs hγ h_step_hyp_47996 hy hx hz⟩

theorem separable_mem_lem_2 (hP : CoreArithmeticStruct388) (hk : 0 < k) {p₀ : Plane k d} {L : ℕ} {a : ℕ → ℝ}
    {β : ℕ → ℂ} (h_eq_hyp_4572 : ConvexMeasureNs98 p₀ L a β) (t : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 p₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ∉ ball (β t) r → (w.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hP k d hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -, -⟩ := hu p₀
  set K : Set ℂ := closedBall 0 ρ ∩ ({T : ℂ | T.re ∈ Icc (a t) (a (t + 1))} ∩ (ball (β t) r)ᶜ) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 ρ).inter_right ((isClosed_Icc.preimage Complex.continuous_re).inter
      isOpen_ball.isClosed_compl)
  have hsep : ∀ T ∈ K, (p₀.F T).Separable := by
    rintro T ⟨-, hT, h_le_hyp_12414⟩
    by_contra hns
    obtain ⟨s, hs, rfl⟩ := h_eq_hyp_4572.2.2 T (Or.inl hns)
    have core_arithmetic_eq_of_has_deriv_lem_2 := h_eq_hyp_4572.2.1 s hs
    have hst : s = t := by
      rcases lt_trichotomy s t with h | h | h
      · have : a (s + 1) ≤ a t := h_eq_hyp_4572.1.monotone h
        linarith [core_arithmetic_eq_of_has_deriv_lem_2.2, hT.1]
      · exact h
      · have : a (t + 1) ≤ a s := h_eq_hyp_4572.1.monotone h
        linarith [core_arithmetic_eq_of_has_deriv_lem_2.1, hT.2]
    subst hst
    exact h_le_hyp_12414 (mem_ball_self hr)
  have h_eventually_hyp_102 : ∀ᶠ w in 𝓝 p₀, ∀ T ∈ K, (w.F T).Separable :=
    hKc.eventually_forall_of_forall_eventually fun T hT => hopen.mem_nhds (hsep T hT)
  filter_upwards [h_eventually_hyp_102, hρ] with w h1 h2 T hT h_le_hyp_12414
  by_cases hn : ρ < ‖T‖
  · exact h2 T hn
  · exact h1 T ⟨mem_closedBall_zero_iff.2 (not_lt.1 hn), hT, h_le_hyp_12414⟩

section Frame

variable (S : Frame k d) (w : Plane k d) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop}

private lemma combinatorics_graph_prop_of_separable_lem_4 (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_step_hyp_47996 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, MatrixLinearNs2330 w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x h : ℝ} (hx : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2)) (hxl : ∀ τ, MatrixLinearNs2330 w x τ)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  set A := β₀.re - r / 2 with hA
  set hl := β₀.im - r / 2 with h_step_hyp_60428
  have h_step_hyp_28514 : hl ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨le_rfl, by linarith⟩
  have core_arithmetic_eq_lem_15176 : dist (S.Y j (w, x, h)) z < ρ ↔ dist (S.Y j (w, x, hl)) z < ρ := by
    refine combinatorics_graph_iff_of_cont_lem hsep isPreconnected_Icc (γ := fun τ => S.Y j (w, x, τ)) ?_ ?_ hh h_step_hyp_28514 hz
    · refine fun τ _ => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (g := S.Y j) (f := fun τ : ℝ => (w, x, τ)) ((S.line w x τ hxl).2.1 j)
        (by fun_prop)
    · exact fun τ hτ => h_step_hyp_47996 _ (combinatorics_graph_mem_of_abs_lem hr hx hτ) _ (linear_recurrence_prop_lem_102 S w hxl τ j)
  have h_coeff_nat_deg_eq_hyp : ∀ τ, MatrixLinearNs2330 w A τ := fun τ => hreg _ ⟨le_rfl, by simp only [hA]; linarith⟩
    (combinatorics_graph_prop_of_abs_lem_44 hr (by simp only [hA]; rw [show β₀.re - r / 2 - β₀.re = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)]))
  have hadm : ConvexMeasureNs1540 w A x hl := by
    refine ⟨hx.1, fun τ => ⟨h_coeff_nat_deg_eq_hyp τ, hxl τ⟩, fun x' hx' => hreg _ ⟨hx'.1, hx'.2.trans hx.2⟩ ?_⟩
    exact combinatorics_graph_prop_of_abs_lem_26 hr (by simp only [h_step_hyp_60428]; rw [show β₀.im - r / 2 - β₀.im = -(r / 2) by ring, abs_neg,
      abs_of_pos (by linarith)])
  obtain ⟨η, hη, h_norm_hyp_88, h_step_hyp_22602, h_le_hyp_13594⟩ := S.cross w A x hl j hadm
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152 x hx.1 hx.2 hxl, Equiv.Perm.one_apply] at h_le_hyp_13594
  have hc : dist (η x) z < ρ ↔ dist (η A) z < ρ := by
    refine combinatorics_graph_iff_of_cont_lem hsep isPreconnected_Icc hη ?_ ⟨hx.1, le_rfl⟩ ⟨le_rfl, hx.1⟩ hz
    exact fun x' hx' => h_step_hyp_47996 _ (combinatorics_graph_mem_of_abs_lem hr ⟨hx'.1, hx'.2.trans hx.2⟩ h_step_hyp_28514) _ (h_norm_hyp_88 x' hx')
  rw [core_arithmetic_eq_lem_15176, ← h_le_hyp_13594, hc, h_step_hyp_22602]

theorem combinatorics_graph_prop_of_separable_lem (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_step_hyp_47996 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, MatrixLinearNs2330 w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {x x' h : ℝ} (hx : β₀.re - r / 2 ≤ x) (hx' : x' ≤ β₀.re + r / 2) (hadm : ConvexMeasureNs1540 w x x' h)
    (hh : h ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (S.Y (S.M w x x' h j) (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (S.Y j (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have hxI : x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx, hadm.1.trans hx'⟩
  have h_mem_hyp_3220 : x' ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨hx.trans hadm.1, hx'⟩
  obtain ⟨η, hη, h_norm_hyp_88, h_le_hyp_13594, h_step_hyp_23304⟩ := S.cross w x x' h j hadm
  have hc : dist (η x') z < ρ ↔ dist (η x) z < ρ := by
    refine combinatorics_graph_iff_of_cont_lem hsep isPreconnected_Icc hη ?_ ⟨hadm.1, le_rfl⟩ ⟨le_rfl, hadm.1⟩ hz
    exact fun y hy => h_step_hyp_47996 _ (combinatorics_graph_mem_of_abs_lem hr ⟨hx.trans hy.1, hy.2.trans hx'⟩ hh) _ (h_norm_hyp_88 y hy)
  rw [← combinatorics_graph_prop_of_separable_lem_4 S w hr hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 h_mem_hyp_3220 (fun τ => (hadm.2.1 τ).2) hh _ hz, ← h_step_hyp_23304, hc, h_le_hyp_13594,
    combinatorics_graph_prop_of_separable_lem_4 S w hr hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 hxI (fun τ => (hadm.2.1 τ).1) hh _ hz]

theorem combinatorics_graph_prop_of_separable_lem_2 (hk : 0 < k) (hr : 0 < r) (hP : CoreArithmeticStruct388)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) → (w.F T).Separable)
    (h_step_hyp_47996 : ∀ T ∈ ball β₀ r, ∀ Y, (w.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, MatrixLinearNs2330 w x τ) →
      S.M w (β₀.re - r / 2) x (β₀.im - r / 2) = 1)
    {q : ℂ × ℂ} (hq : q.1 ∈ ball β₀ (r / 4)) {v : Fin k} (core_arithmetic_eq_lem_15176 : IsTendstoEqPred6 S w q v) {z : ℂ} (hz : P z)
    (hqz : dist q.2 z < ρ) : dist (S.Y v (w, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  have h_step_hyp_9328 : ‖q.1 - β₀‖ < r / 4 := by rw [← Complex.dist_eq]; exact hq
  have core_arithmetic_eq_of_has_deriv_lem_2 : |q.1.re - β₀.re| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (q.1 - β₀)) h_step_hyp_9328
  have core_arithmetic_eq_of_has_deriv_lem : |q.1.im - β₀.im| < r / 4 :=
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (q.1 - β₀)) h_step_hyp_9328
  rw [abs_lt] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
  have hfin : (Complex.re '' {T : ℂ | ¬(w.F T).Separable}).Finite :=
    (((hP k d hk).2.2 w).2.1).image _
  have CoreArithmeticNs3744 : ∀ᶠ b in 𝓝[>] q.1.re, dist (S.Y v (w, b, q.1.im)) z < ρ :=
    core_arithmetic_eq_lem_15176.eventually (isOpen_ball.mem_nhds (mem_ball.2 hqz))
  have E2 : ∀ᶠ b in 𝓝[>] q.1.re, b < β₀.re + r / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have PolynomialRingsNs606 : ∀ᶠ b in 𝓝[>] q.1.re, q.1.re < b := self_mem_nhdsWithin
  have CoreArithmeticNs2568 : ∀ᶠ b in 𝓝[>] q.1.re, ∀ c ∈ Complex.re '' {T : ℂ | ¬(w.F T).Separable}, b ≠ c := by
    refine (Filter.eventually_all_finite hfin).2 fun c _ => ?_
    by_cases hc : c ≤ q.1.re
    · filter_upwards [PolynomialRingsNs606] with b hb
      exact (lt_of_le_of_lt hc hb).ne'
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hc))] with b hb
      exact (show b < c from hb).ne
  obtain ⟨b, h1, h2, h3, h4⟩ := (CoreArithmeticNs3744.and (E2.and (PolynomialRingsNs606.and CoreArithmeticNs2568))).exists
  have hbl : ∀ τ, MatrixLinearNs2330 w b τ := by
    intro τ
    by_contra hns
    exact h4 _ ⟨⟨b, τ⟩, hns, rfl⟩ rfl
  have hx : b ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) := ⟨by linarith, h2.le⟩
  have hh : q.1.im ∈ Icc (β₀.im - r / 2) (β₀.im + r / 2) := ⟨by linarith, by linarith⟩
  exact (combinatorics_graph_prop_of_separable_lem_4 S w hr hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 hx hbl hh v hz).1 h1

end Frame

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs.CombinatoricsGraphFrameNs
