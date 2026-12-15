import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs1686

theorem diff_det_eq_of_matrix_lem_10 {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℂ → Matrix κ κ ℂ} {t : ℂ}
    (h : ∀ a b, DifferentiableAt ℂ (fun u => M u a b) t) :
    DifferentiableAt ℂ (fun u => (M u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

theorem tendsto_ne_lem_4 {n : ℤ} (hn : 0 < n) :
    Tendsto (fun u : ℂ => u ^ n) (𝓝[≠] 0) (𝓝 0) := by
  lift n to ℕ using hn.le
  have hn' : n ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zpow_natCast]
  have h := (continuous_pow n : Continuous fun u : ℂ => u ^ n).tendsto 0
  rw [zero_pow hn'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_eq_lem_510 {f : ℂ → ℂ} {z c : ℂ} {N : ℤ}
    (h : Tendsto (fun u => f (z + u) / u ^ N) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => f t / (t - z) ^ N) (𝓝[≠] z) (𝓝 c) := by
  have h1 : Tendsto (fun t : ℂ => t - z) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    ·       exact ((continuous_sub_right z).tendsto' z 0 (sub_self z)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => sub_ne_zero.2 ht
  refine (h.comp h1).congr fun t => ?_
  simp only [Function.comp_apply, add_sub_cancel]

theorem sum_prod_mem_lem_16 {ι : Type} {Z : Finset ι} (N : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ z ∈ Z, u ^ N z = u ^ ∑ z ∈ Z, N z := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

theorem sum_mem_of_diff_tendsto_lem (D : ℂ → ℂ) (Z : Finset ℂ) (N : ℂ → ℤ) (W M : ℤ)
    (hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0)
    (hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c))
    (hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ W * D u⁻¹ / u ^ M) (𝓝[≠] 0) (𝓝 c)) :
    W = M + ∑ z ∈ Z, N z := by
  classical
  choose! c hc0 hct using hz
  obtain ⟨IsWittSubspaceExistsPred284, h_step_hyp_22536, h_step_hyp_11478⟩ := hinf
  set P : ℂ → ℂ := fun t => ∏ z ∈ Z, (t - z) ^ N z with h_step_hyp_50862
  set Q : ℂ → ℂ → ℂ := fun z t => ∏ z' ∈ Z.erase z, (t - z') ^ N z' with h_step_hyp_55996
  set G : ℂ → ℂ := fun t => if t ∈ Z then c t / Q t t else D t / P t with h_step_hyp_17858
  have hPQ : ∀ z ∈ Z, ∀ t, P t = (t - z) ^ N z * Q z t := fun z hz t =>
    (Finset.mul_prod_erase Z (fun z' => (t - z') ^ N z') hz).symm
  have hP0 : ∀ t ∉ Z, P t ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hz))
  have h_ne_zero_hyp_604 : ∀ z, Q z z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun z' hz' =>
      zpow_ne_zero _ (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hz' h.symm)
  have h_eq_hyp_4996 : ∀ t ∉ Z, DifferentiableAt ℂ P t := fun t ht =>
    DifferentiableAt.fun_finsetProd fun z hz =>
      (differentiableAt_id.sub_const z).zpow
        (Or.inl (by simp only [id, sub_ne_zero]; rintro rfl; exact ht hz))
  have matrix_linear_eq_lem_12664 : ∀ z, ContinuousAt (Q z) z := fun z =>
    (DifferentiableAt.fun_finsetProd fun z' hz' => (differentiableAt_id.sub_const z').zpow
      (Or.inl (by
        simp only [id, sub_ne_zero]; rintro rfl
        exact Finset.ne_of_mem_erase hz' rfl))).continuousAt
  have h_step_hyp_32706 : ∀ t ∉ Z, G =ᶠ[𝓝 t] fun t => D t / P t := fun t ht => by
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ht] with t' ht'
    have ht'' : t' ∉ Z := ht'
    simp only [h_step_hyp_17858, ht'', ↓reduceIte]
  have h_diff_hyp_72 : ∀ t ∉ Z, DifferentiableAt ℂ G t := fun t ht =>
    ((hD t ht).1.div (h_eq_hyp_4996 t ht) (hP0 t ht)).congr_of_eventuallyEq (h_step_hyp_32706 t ht)
  have h_eq_hyp_7670 : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact h_diff_hyp_72 z hz
    set s : Set ℂ := (↑(Z.erase z) : Set ℂ)ᶜ
    have hs : s ∈ 𝓝 z :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have h_ne_zero_hyp_1822 : ∀ t ∈ s, t ≠ z → t ∉ Z := fun t primeSpectrumIdealPrimeDef h_step_hyp_18114 h_le_hyp_6272 =>
      primeSpectrumIdealPrimeDef (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h_step_hyp_18114, h_le_hyp_6272⟩))
    have h1 : DifferentiableOn ℂ G (s \ {z}) := fun t ht =>
      (h_diff_hyp_72 t (h_ne_zero_hyp_1822 t ht.1 ht.2)).differentiableWithinAt
    have h2 : ContinuousAt G z := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h_step_hyp_8710 : G z = c z / Q z z := by simp only [h_step_hyp_17858, hz, ↓reduceIte]
      rw [h_step_hyp_8710]
      have hlim := (tendsto_eq_lem_510 (hct z hz)).div
        ((matrix_linear_eq_lem_12664 z).tendsto.mono_left nhdsWithin_le_nhds) (h_ne_zero_hyp_604 z)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with t ht primeSpectrumIdealPrimeDef
      have h_le_hyp_6272 : t ∉ Z := h_ne_zero_hyp_1822 t primeSpectrumIdealPrimeDef ht
      simp only [Pi.div_apply, h_step_hyp_17858, h_le_hyp_6272, ↓reduceIte, hPQ z hz t, div_div]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨h1, h2⟩).differentiableAt hs
  have h_ne_zero_hyp_1506 : ∀ t, G t ≠ 0 := by
    intro t
    by_cases ht : t ∈ Z
    · simp only [h_step_hyp_17858, ht, ↓reduceIte]; exact div_ne_zero (hc0 t ht) (h_ne_zero_hyp_604 t)
    · simp only [h_step_hyp_17858, ht, ↓reduceIte]; exact div_ne_zero (hD t ht).2 (hP0 t ht)
  set S : ℤ := ∑ z ∈ Z, N z
  set K : ℤ := M + S - W
  set R : ℂ → ℂ := fun u => ∏ z ∈ Z, (1 - z * u) ^ N z with h_eq_hyp_7114
  have h_le_hyp_12520 : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have : ContinuousAt R 0 := (DifferentiableAt.fun_finsetProd fun z _ =>
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul z)).zpow
        (Or.inl (by simp))).continuousAt
    have h := this.tendsto
    simp only [h_eq_hyp_7114, mul_zero, sub_zero, one_zpow, Finset.prod_const_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h_le_hyp_776 : (↑Z : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ :=
    Bornology.isBounded_def.1 (Set.Finite.isBounded Z.finite_toSet)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u⁻¹ ∈ (↑Z : Set ℂ)ᶜ :=
    eventually_mem_nhdsWithin.and (Filter.tendsto_inv₀_nhdsNE_zero.eventually h_le_hyp_776)
  have h_step_hyp_48540 : Tendsto (fun u => G u⁻¹ / u ^ K) (𝓝[≠] 0) (𝓝 IsWittSubspaceExistsPred284) := by
    have h := h_step_hyp_11478.div h_le_hyp_12520 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with u hu
    have hu0 : u ≠ 0 := hu.1
    have h_step_hyp_54954 : u⁻¹ ∉ Z := hu.2
    simp only [Pi.div_apply]
    have h_val_hyp_196 : P u⁻¹ = (u ^ S)⁻¹ * R u := by
      simp only [h_step_hyp_50862, h_eq_hyp_7114, S]
      rw [← sum_prod_mem_lem_16 N hu0, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [← inv_zpow, ← mul_zpow]
      congr 1
      field_simp
    simp only [h_step_hyp_17858, h_step_hyp_54954, ↓reduceIte, h_val_hyp_196, K]
    rw [zpow_sub₀ hu0, zpow_add₀ hu0]
    rcases eq_or_ne (R u) 0 with hR | hR
    · simp [hR]
    · have h1 := zpow_ne_zero W hu0
      have h2 := zpow_ne_zero M hu0
      have h3 := zpow_ne_zero S hu0
      field_simp
  have h_tendsto_hyp_126 : Tendsto (fun t : ℂ => t⁻¹) (Filter.cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded'
  have hK : K = 0 := by
    rcases lt_trichotomy K 0 with hK | hK | hK
    · exfalso
      have h1 : Tendsto (fun u => (G u⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := (h_step_hyp_48540.inv₀ h_step_hyp_22536).mul (tendsto_ne_lem_4 (neg_pos.2 hK))
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        rw [inv_div, zpow_neg]
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto (fun t => (G t)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp h_tendsto_hyp_126).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact inv_ne_zero (h_ne_zero_hyp_1506 0) ((h_eq_hyp_7670.inv h_ne_zero_hyp_1506).apply_eq_of_tendsto_cocompact 0 h2)
    · exact hK
    · exfalso
      have h1 : Tendsto (fun u => G u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := h_step_hyp_48540.mul (tendsto_ne_lem_4 hK)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto G (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp h_tendsto_hyp_126).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact h_ne_zero_hyp_1506 0 (h_eq_hyp_7670.apply_eq_of_tendsto_cocompact 0 h2)
  simp only [K] at hK
  omega

end MatrixLinearNs1686

namespace MatrixLinearNs1686

theorem sum_iff_lem_32 {X : Type} {C : MatrixLinearNs626 X 1} {t : ℂ} {x : X} :
    x ∈ C.abs_le_lem_6 (fun _ => t) ↔ x ∈ C.Ω ∧ C.p x 0 = t := by
  simp only [MatrixLinearNs626.abs_le_lem_6, mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h => by rw [h], fun h => funext fun i => ?_⟩
  rw [Subsingleton.elim i 0, h]

theorem matrix_linear_mem_of_norm_lem_2 {e : ℕ} {r : ℝ} {s u : ℂ} (he : 0 < e) (hu : u ≠ 0) (complex_analytic_ne_zero_lem_68 : ‖u‖ < r)
    (hs : s ^ e = u) : s ∈ IsNormAbsNeZeroPred2 e r := by
  refine ⟨fun h => hu (by rw [← hs, h, zero_pow he.ne']), ?_⟩
  rw [← norm_pow, hs]
  exact complex_analytic_ne_zero_lem_68

theorem sum_mem_of_ncard_lem {X : Type} {C : MatrixLinearNs626 X 1} {k : ℕ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X}
    (CoreArithmeticInjNs2 : Fin k → Prop) [DecidablePred CoreArithmeticInjNs2] (t u : ℂ) (hfin : (C.abs_le_lem_6 (fun _ => t)).Finite)
    (hA : ∀ i, CoreArithmeticInjNs2 i → ∀ s, s ^ e i = u → σ i s ∈ C.abs_le_lem_6 (fun _ => t))
    (hB : ∀ x ∈ C.abs_le_lem_6 (fun _ => t), ∃ i s, CoreArithmeticInjNs2 i ∧ s ^ e i = u ∧ σ i s = x)
    (hC : ∀ i j s s', CoreArithmeticInjNs2 i → CoreArithmeticInjNs2 j → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s')
    (g : X → ℂ) :
    ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), g x =
      ∑ i : {i // CoreArithmeticInjNs2 i}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u}, g (σ i.1 s) := by
  have hT : C.abs_le_lem_6 (fun _ => t) = ⋃ i : {i // CoreArithmeticInjNs2 i}, σ i.1 '' {s | s ^ e i.1 = u} := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨i, s, hi, hs, rfl⟩ := hB x hx
      exact ⟨⟨i, hi⟩, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact hA _ i.2 _ hs
  rw [hT, finsum_mem_iUnion, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => finsum_mem_image fun s hs s' hs' h => ?_
    exact (hC _ _ _ _ i.2 i.2 hs hs' h).2
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact hij (Subtype.ext (hC _ _ _ _ i.2 j.2 hs hs' h.symm).1)
  · intro i
    refine hfin.subset ?_
    rintro x ⟨s, hs, rfl⟩
    exact hA _ i.2 _ hs

theorem matrix_linear_exists_of_mvpoly_poly_lem_42 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.IsConvexMeasurePropPred2 β e σ r) {z u : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) (hu : u ≠ 0) (complex_analytic_ne_zero_lem_68 : ‖u‖ < r) :
    (∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.abs_le_lem_6 (fun _ => z + u)) ∧
    (∀ x ∈ C.abs_le_lem_6 (fun _ => z + u), ∃ i s, β i = some z ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = some z → β j = some z → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, h_mem_hyp_1056, huniq⟩ := hE
  have hA : ∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.abs_le_lem_6 (fun _ => z + u) := by
    intro i hi s hs
    have artin_galois_eq_lem_3870 := matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 i).1 hu complex_analytic_ne_zero_lem_68 hs
    refine sum_iff_lem_32.2 ⟨((h_mem_hyp_1056 i).2.2.2 s artin_galois_eq_lem_3870).1, ?_⟩
    rw [((h_mem_hyp_1056 i).2.2.2 s artin_galois_eq_lem_3870).2, hi]
    simp only [convexMeasureDef_864, Option.elim, hs]
  have h_step_hyp_47996 : ∀ x, C.p x 0 = z + u →
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r :=
    fun x hxp => ⟨z, hz, by rw [hxp, add_sub_cancel_left]; exact complex_analytic_ne_zero_lem_68⟩
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨h_mem_hyp_2324, hxp⟩ := sum_iff_lem_32.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x h_mem_hyp_2324 (Or.inr (h_step_hyp_47996 x hxp))
    have hp := ((h_mem_hyp_1056 i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have artin_galois_eq_lem_7136 : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    have hs0 : s ^ e i ≠ 0 := pow_ne_zero _ hs.1
    rcases hb : β i with _ | b
    · exfalso
      simp only [hb, convexMeasureDef_864, Option.elim] at hp
      have h1 : r⁻¹ < ‖z + u‖ := by
        rw [hp, norm_inv]
        exact (inv_lt_inv₀ hr (norm_pos_iff.2 hs0)).2 artin_galois_eq_lem_7136
      have h2 : ‖z + u‖ < r⁻¹ :=
        lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots z hz).1])
      linarith
    · simp only [hb, convexMeasureDef_864, Option.elim] at hp
      have h_step_hyp_47926 := (h_mem_hyp_1056 i).2.1 b hb
      by_cases hbz : b = z
      · subst hbz
        exact ⟨i, s, hb, add_left_cancel hp.symm, hσ⟩
      · exfalso
        have h1 := (hroots z hz).2 b h_step_hyp_47926 hbz
        have h2 : ‖b - z‖ < 2 * r := by
          have : b - z = u - s ^ e i := by linear_combination -hp
          rw [this]
          linarith [norm_sub_le u (s ^ e i)]
        linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨h_mem_hyp_2324, hxp⟩ := sum_iff_lem_32.1 (hA i hi s hs)
    obtain ⟨p, -, h_mem_hyp_3092⟩ := huniq _ h_mem_hyp_2324 (Or.inr (h_step_hyp_47996 _ hxp))
    have h1 := h_mem_hyp_3092 (i, s) ⟨matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 i).1 hu complex_analytic_ne_zero_lem_68 hs, rfl⟩
    have h2 := h_mem_hyp_3092 (j, s') ⟨matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 j).1 hu complex_analytic_ne_zero_lem_68 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem matrix_linear_exists_of_norm_lem {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.IsConvexMeasurePropPred2 β e σ r) {u : ℂ} (hu : u ≠ 0) (complex_analytic_ne_zero_lem_68 : ‖u‖ < r) :
    (∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.abs_le_lem_6 (fun _ => u⁻¹)) ∧
    (∀ x ∈ C.abs_le_lem_6 (fun _ => u⁻¹), ∃ i s, β i = none ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = none → β j = none → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, h_mem_hyp_1056, huniq⟩ := hE
  have hA : ∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.abs_le_lem_6 (fun _ => u⁻¹) := by
    intro i hi s hs
    have artin_galois_eq_lem_3870 := matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 i).1 hu complex_analytic_ne_zero_lem_68 hs
    refine sum_iff_lem_32.2 ⟨((h_mem_hyp_1056 i).2.2.2 s artin_galois_eq_lem_3870).1, ?_⟩
    rw [((h_mem_hyp_1056 i).2.2.2 s artin_galois_eq_lem_3870).2, hi]
    simp only [convexMeasureDef_864, Option.elim, hs]
  have h_eq_hyp_6070 : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.2 hu)).2 complex_analytic_ne_zero_lem_68
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨h_mem_hyp_2324, hxp⟩ := sum_iff_lem_32.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x h_mem_hyp_2324 (Or.inl (by rw [hxp]; exact h_eq_hyp_6070))
    have hp := ((h_mem_hyp_1056 i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have artin_galois_eq_lem_7136 : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    rcases hb : β i with _ | b
    · simp only [hb, convexMeasureDef_864, Option.elim] at hp
      exact ⟨i, s, hb, (inv_inj.1 hp).symm, hσ⟩
    · exfalso
      simp only [hb, convexMeasureDef_864, Option.elim] at hp
      have h_step_hyp_47926 := (h_mem_hyp_1056 i).2.1 b hb
      have h2 : ‖u⁻¹‖ < r⁻¹ := by
        rw [hp]
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots b h_step_hyp_47926).1])
      linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨h_mem_hyp_2324, hxp⟩ := sum_iff_lem_32.1 (hA i hi s hs)
    obtain ⟨p, -, h_mem_hyp_3092⟩ := huniq _ h_mem_hyp_2324 (Or.inl (by rw [hxp]; exact h_eq_hyp_6070))
    have h1 := h_mem_hyp_3092 (i, s) ⟨matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 i).1 hu complex_analytic_ne_zero_lem_68 hs, rfl⟩
    have h2 := h_mem_hyp_3092 (j, s') ⟨matrix_linear_mem_of_norm_lem_2 (h_mem_hyp_1056 j).1 hu complex_analytic_ne_zero_lem_68 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem diff_matrix_mem_of_mvpoly_poly_lem {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} (hs : C.IsMvpolyPolyAbsNeZeroPred2)
    (hL : IsMvpolyPolyDerivNeZeroPred) (b : Fin C.deg_ne_lem → X → ℂ)
    (hb : ∀ a, C.ComplexAnalyticNs154 (b a))
    (hind : ∀ c : Fin C.deg_ne_lem → ℂ, ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 →
      (∀ x ∈ C.abs_le_lem_6 ξ, ∑ a, c a * b a x = 0) → c = 0)
    {t : ℂ} (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ
      (fun t => (Matrix.of fun a a' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), b a x * b a' x).det) t ∧
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), b a x * b a' x).det ≠ 0 := by
  obtain ⟨-, -, h_exists_hyp_148, -, -, -, -, -⟩ := hL 1 X C hs
  have hopen : IsOpen {ξ : Space2 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval C.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨σ, hσ, hbij⟩ := h_exists_hyp_148 (ball (fun _ => t) ε) isOpen_ball (convex_ball _ _) hball
  have hsum : ∀ ξ ∈ ball (fun _ : Fin 1 => t) ε, ∀ g : X → ℂ,
      ∑ᶠ x ∈ C.abs_le_lem_6 ξ, g x = ∑ j, g (σ j ξ) := by
    intro ξ hξ g
    rw [← finsum_mem_eq_of_bijOn (fun j => σ j ξ) (hbij ξ hξ) (fun j _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have core_arithmetic_prop_lem_2620 : ∀ u : ℂ, u ∈ ball t ε → (fun _ : Fin 1 => u) ∈ ball (fun _ : Fin 1 => t) ε := by
    intro u hu
    rw [mem_ball, dist_pi_const]
    exact hu
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ u in 𝓝 t,
      (Matrix.of fun a a' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => u), b a x * b a' x).det =
      (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => u)) * b a' (σ j (fun _ => u))).det := by
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    congr 1
    ext a a'
    simp only [Matrix.of_apply]
    exact hsum _ (core_arithmetic_prop_lem_2620 u hu) _
  have matrix_linear_exists_lem_288 : DifferentiableAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hcomp : ∀ a j, DifferentiableAt ℂ (fun u : ℂ => b a (σ j (fun _ => u))) t := by
    intro a j
    have h1 : DifferentiableAt ℂ (b a ∘ σ j) (fun _ => t) :=
      ((hb a) _ _ (hσ j)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    exact h1.comp (f := fun u : ℂ => (fun _ : Fin 1 => u)) t matrix_linear_exists_lem_288
  refine ⟨?_, ?_⟩
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ matrix_linear_eq_of_mvpoly_poly_lem_12
    refine diff_det_eq_of_matrix_lem_10 fun a a' => ?_
    simp only [Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun j _ => (hcomp a j).fun_mul (hcomp a' j)
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds]
    set B : Matrix (Fin C.deg_ne_lem) (Fin C.deg_ne_lem) ℂ := Matrix.of fun a j => b a (σ j (fun _ => t))
    have hM : (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => t)) * b a' (σ j (fun _ => t))) =
        B * B.transpose := by
      ext a a'
      simp [B, Matrix.mul_apply]
    rw [hM, Matrix.det_mul, Matrix.det_transpose]
    refine mul_self_ne_zero.2 fun hB => ?_
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hB
    refine abs_sum_le_lem_246 (hind v _ ht fun x hx => ?_)
    obtain ⟨j, -, rfl⟩ := (hbij _ (mem_ball_self hε)).surjOn hx
    have := congrFun core_arithmetic_eq_lem_15176 j
    simpa [Matrix.vecMul, dotProduct, B] using this

end MatrixLinearNs1686

namespace MatrixLinearNs1686

theorem matrix_linear_eventually_lem_30 (e : ℕ) (r : ℝ) : IsOpen (IsNormAbsNeZeroPred2 e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem matrix_linear_eventually_lem_174 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 e r := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const
      (by simp [zero_pow he.ne', hr])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with s hs hs'
  exact ⟨hs, hs'⟩

theorem matrix_linear_eq_lem_6982 {f : ℂ → ℂ} {n ν : ℤ} (h : IsNormEventuallyPred f (ν - n)) :
    IsNormEventuallyPred (fun s => s ^ n * f s) ν := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
  have core_arithmetic_le_lem_1142 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
  have hpos : 0 < ‖s‖ ^ n := zpow_pos (norm_pos_iff.2 hs0) n
  rw [norm_mul, norm_zpow]
  calc ‖s‖ ^ n * ‖f s‖ ≤ ‖s‖ ^ n * (c * ‖s‖ ^ (ν - n)) := mul_le_mul_of_nonneg_left hs hpos.le
    _ = c * ‖s‖ ^ ν := by
      rw [zpow_sub₀ core_arithmetic_le_lem_1142]
      field_simp

theorem sum_mem_lem_1564 {α : Type} {s : Set α} (hs : s.Finite) (c : ℂ) (f : α → ℂ) :
    ∑ᶠ x ∈ s, c * f x = c * ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.mul_sum]

theorem sum_mem_lem_1864 {k : ℕ} (β : Fin k → Option ℂ) (f : Fin k → ℤ) :
    ∑ i, f i = ∑ i : {i // β i = none}, f i.1 +
      ∑ z ∈ Finset.univ.biUnion (fun i => (β i).toFinset), ∑ i : {i // β i = some z}, f i.1 := by
  have h1 : ∑ i : {i // β i = none}, f i.1 = ∑ i, if β i = none then f i else 0 :=
    (Finset.sum_subtype (Finset.univ.filter fun i => β i = none) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  have h2 : ∀ z, ∑ i : {i // β i = some z}, f i.1 = ∑ i, if β i = some z then f i else 0 :=
    fun z => (Finset.sum_subtype (Finset.univ.filter fun i => β i = some z) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  rw [h1, Finset.sum_congr rfl (fun z _ => h2 z), Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hb : β i with _ | z0
  · simp
  · have : z0 ∈ Finset.univ.biUnion (fun i => (β i).toFinset) :=
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hb]⟩
    simp [this]

theorem sum_eq_lem_20 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ} (hL : CoreArithmeticNs134)
    (h_le_hyp_1704 : DiffMatrixDetStruct) (hs : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r)
    (b : Fin C.deg_ne_lem → X → ℂ) (w : Fin C.deg_ne_lem → ℤ)
    (h_exists_hyp_286 : ∀ a, b a ∈ matrixLinearDef_1330 C β e σ ν (w a))
    (hind : ∀ c : Fin C.deg_ne_lem → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.abs_le_lem_6 ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → IsNormEventuallyPred (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → IsNormEventuallyPred (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s))
        (ν i + e i)) → c = 0)) :
    2 * ∑ a, w a = ∑ i, (2 * ν i + e i - 1) := by
  classical
  have h_exp_le_hyp_114 := hE
  obtain ⟨hr, hroots, h_mem_hyp_1056, huniq⟩ := h_exp_le_hyp_114
  have h_exists_hyp_148 := hL.deriv_sum_eq_of_analytic_lem 1 X C hs
  have h_eq_hyp_4946 := hL.val_fld_3106 X C k β e σ r hs hE
  have h_step_hyp_41548 : ∀ a, C.ComplexAnalyticNs154 (b a) := fun a => (h_exists_hyp_286 a).1
  have h_eq_hyp_1706 := h_eq_hyp_4946.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos C.deg_ne_lem with h0 | hpos
  · have hk : ∀ i : Fin k, False := by
      intro i
      have hm : 0 < min r 1 := lt_min hr one_pos
      set s : ℂ := ((min r 1 / 2 : ℝ) : ℂ) with h_step_hyp_2560
      have hsn : ‖s‖ = min r 1 / 2 := by
        rw [h_step_hyp_2560, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have artin_galois_eq_lem_3870 : s ∈ IsNormAbsNeZeroPred2 (e i) r := by
        refine ⟨fun h => by rw [h, norm_zero] at hsn; linarith, ?_⟩
        have h1 : ‖s‖ ^ e i ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _)
          (by rw [hsn]; linarith [min_le_right r 1]) (h_mem_hyp_1056 i).1.ne'
        linarith [min_le_left r 1]
      have hx := (h_mem_hyp_1056 i).2.2.2 s artin_galois_eq_lem_3870
      have hcard := h_exists_hyp_148.2.1 _ (hs.2.1 _ hx.1)
      have hmem : σ i s ∈ C.abs_le_lem_6 (C.p (σ i s)) := ⟨hx.1, rfl⟩
      have := (Set.ncard_pos (hs.2.2.2 _)).2 ⟨_, hmem⟩
      omega
    have : IsEmpty (Fin k) := ⟨fun i => hk i⟩
    have : IsEmpty (Fin C.deg_ne_lem) := by rw [h0]; infer_instance
    simp
  set Z : Finset ℂ := Finset.univ.biUnion (fun i => (β i).toFinset) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : ∀ z, z ∈ Z ↔ ∃ i, β i = some z := by simp [h_step_hyp_32496]
  have h_step_hyp_47048 : ∀ t : ℂ, MvPolynomial.eval (fun _ => t) C.Δ = 0 → t ∈ Z := by
    intro t ht
    have h := h_eq_hyp_1706 (some t) (fun c hc => by cases hc; exact ht)
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne hpos.ne')
    exact (IsConvexMeasureExistsPred82 t).2 ⟨i, (Finset.mem_filter.1 hi).2⟩
  set D : ℂ → ℂ := fun t =>
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), b a x * b a' x).det with h_step_hyp_8568
  set N : ℂ → ℤ := fun z => ∑ i : {i // β i = some z}, (2 * ν i.1 + e i.1 - 1) with h_step_hyp_57466
  set M : ℤ := ∑ i : {i // β i = none}, (2 * ν i.1 + e i.1 - 1) with h_step_hyp_22732
  have hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0 := fun t ht =>
    diff_matrix_mem_of_mvpoly_poly_lem hs hL.deriv_sum_eq_of_analytic_lem b h_step_hyp_41548 (fun c ξ => (hind c).1 ξ) (fun h => ht (h_step_hyp_47048 t h))
  have h_step_hyp_47216 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u ∈ ball (0 : ℂ) r :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ball_mem_nhds 0 hr))
  have hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c) := by
    intro z h_eq_hyp_194
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := (IsConvexMeasureExistsPred82 z).1 h_eq_hyp_194
    have h_step_hyp_21172 : MvPolynomial.eval (fun _ => z) C.Δ = 0 := (h_mem_hyp_1056 i0).2.1 z matrix_linear_eq_zero_lem_1390
    have hcard : Fintype.card (Fin C.deg_ne_lem) = ∑ i : {i // β i = some z}, e i.1 := by
      rw [Fintype.card_fin, ← h_eq_hyp_1706 (some z) (fun c hc => by cases hc; exact h_step_hyp_21172)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.deg_ne_lem) (i : {i // β i = some z}), IsNormEventuallyPred (b a ∘ σ i.1) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (b a ∘ σ i.1) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (h_exists_hyp_286 a).2.2 i.1
        simpa [i.2, Option.elim] using h
      · filter_upwards [matrix_linear_eventually_lem_174 (h_mem_hyp_1056 i.1).1 hr] with s hs'
        exact (h_eq_hyp_4946.1 (b a) i.1 (h_step_hyp_41548 a)).differentiableAt ((matrix_linear_eventually_lem_30 _ _).mem_nhds hs')
    obtain ⟨c, hc0, hc⟩ := h_le_hyp_1704 {i // β i = some z} (Fin C.deg_ne_lem) (fun i => e i.1) (fun i => ν i.1)
      (fun a i => b a ∘ σ i.1) (fun i => (h_mem_hyp_1056 i.1).1) hcard hF
      (fun c hc => (hind c).2.1 z h_step_hyp_21172 fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [h_step_hyp_47216] with u hu
    have hu0 : u ≠ 0 := hu.1
    have complex_analytic_ne_zero_lem_68 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := matrix_linear_exists_of_mvpoly_poly_lem_42 hE h_step_hyp_21172 hu0 complex_analytic_ne_zero_lem_68
    simp only [h_step_hyp_8568, h_step_hyp_57466]
    congr 2
    ext a a'
    simp only [Matrix.of_apply]
    rw [sum_mem_of_ncard_lem (fun i => β i = some z) (z + u) u (hs.2.2.2 _) hA hB hC]
    rfl
  have hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ (2 * ∑ a, w a) * D u⁻¹ / u ^ M) (𝓝[≠] 0)
      (𝓝 c) := by
    have hcard : Fintype.card (Fin C.deg_ne_lem) = ∑ i : {i // β i = none}, e i.1 := by
      rw [Fintype.card_fin, ← h_eq_hyp_1706 none (fun c hc => by cases hc)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.deg_ne_lem) (i : {i // β i = none}),
        IsNormEventuallyPred (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ),
          DifferentiableAt ℂ (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (h_exists_hyp_286 a).2.2 i.1
        simp only [i.2, Option.elim] at h
        exact matrix_linear_eq_lem_6982 (f := b a ∘ σ i.1) h
      · filter_upwards [matrix_linear_eventually_lem_174 (h_mem_hyp_1056 i.1).1 hr] with s hs'
        have h1 := (h_eq_hyp_4946.1 (b a) i.1 (h_step_hyp_41548 a)).differentiableAt ((matrix_linear_eventually_lem_30 _ _).mem_nhds hs')
        exact (differentiableAt_id.zpow (Or.inl hs'.1)).fun_mul h1
    obtain ⟨c, hc0, hc⟩ := h_le_hyp_1704 {i // β i = none} (Fin C.deg_ne_lem) (fun i => e i.1) (fun i => ν i.1)
      (fun a i s => s ^ (w a * e i.1) * b a (σ i.1 s)) (fun i => (h_mem_hyp_1056 i.1).1) hcard hF
      (fun c hc => (hind c).2.2 fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [h_step_hyp_47216] with u hu
    have hu0 : u ≠ 0 := hu.1
    have complex_analytic_ne_zero_lem_68 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := matrix_linear_exists_of_norm_lem hE hu0 complex_analytic_ne_zero_lem_68
    have h_step_hyp_1538 : ∀ a a', (∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        u ^ w a * (u ^ w a' * ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => u⁻¹), b a x * b a' x) := by
      intro a a'
      rw [← sum_mem_lem_1564 (hs.2.2.2 _), ← sum_mem_lem_1564 (hs.2.2.2 _),
        sum_mem_of_ncard_lem (fun i => β i = none) u⁻¹ u
        (hs.2.2.2 _) hA hB hC]
      refine Finset.sum_congr rfl fun i _ => finsum_mem_congr rfl fun s hs' => ?_
      have hs'' : s ^ e i.1 = u := hs'
      have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℤ, s ^ (n * (e i.1 : ℤ)) = u ^ n := fun n => by
        rw [mul_comm, zpow_mul, zpow_natCast, hs'']
      rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6]
      ring
    have h_eq_hyp_8270 : (Matrix.of fun a a' => ∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        Matrix.diagonal (fun a => u ^ w a) *
          (Matrix.of fun a a' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => u⁻¹), b a x * b a' x) *
          Matrix.diagonal (fun a => u ^ w a) := by
      ext a a'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, h_step_hyp_1538]
      ring
    simp only [Set.mem_ofPred_eq] at h_eq_hyp_8270
    rw [h_eq_hyp_8270, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, sum_prod_mem_lem_16 _ hu0, two_mul,
      zpow_add₀ hu0]
    simp only [h_step_hyp_8568]
    ring
  have h_eq_hyp_1326 := sum_mem_of_diff_tendsto_lem D Z N (2 * ∑ a, w a) M hD hz hinf
  rw [sum_mem_lem_1864 β, h_eq_hyp_1326]

end MatrixLinearNs1686


theorem MatrixLinearNs1686 : IsMatrixLinearEqPred1142 := by
  intro hL h_le_hyp_1704 hCB X _ C k β e σ r ν hs hE
  obtain ⟨b, w, h_exists_hyp_286, hdim, hind⟩ := hCB X C k β e σ r ν hs hE
  have key := MatrixLinearNs1686.sum_eq_lem_20 hL h_le_hyp_1704 hs hE b w h_exists_hyp_286 hind
  filter_upwards [hdim] with m hm
  rw [hm, ← key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

end Arithmetic2.MilnorWood.Count2
