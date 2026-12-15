import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.TensorLiouvilleNs116

noncomputable section

open Filter Topology

def tensorLiouvilleDef_176 {ℓ : ℕ} (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) : ConvexMeasureNs1122 ℓ where
  r := π.r + h_step_hyp_20498.r
  p := π.p + h_step_hyp_20498.p
  lam := fun m => Fin.append (π.lam m) (h_step_hyp_20498.lam m)
  c := fun m => Fin.append (π.c m) (h_step_hyp_20498.c m)
  κ := Fin.append π.κ h_step_hyp_20498.κ
  coprime_ne_zero_lem_8 := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.coprime_ne_zero_lem_8 m i
    | right i => simpa using h_step_hyp_20498.coprime_ne_zero_lem_8 m i
  tendsto_eventually_lem_16 := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.tendsto_eventually_lem_16 i)
    | right i => simpa using (tendsto_pi_nhds.1 h_step_hyp_20498.tendsto_eventually_lem_16 i)

theorem tensor_liouville_eq_lem_448 {ℓ : ℕ} (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) (m : ℕ) :
    (tensorLiouvilleDef_176 π h_step_hyp_20498).lam m = Fin.append (π.lam m) (h_step_hyp_20498.lam m) := rfl

theorem tensor_liouville_eq_lem_292 {ℓ : ℕ} (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (tensorLiouvilleDef_176 π h_step_hyp_20498).nu_2 m E = Fin.append (π.nu_2 m E) (h_step_hyp_20498.nu_2 m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_176]
  | right i => simp [ConvexMeasureNs1122.nu_2, tensorLiouvilleDef_176]

def tensorLiouvilleDef_158 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorLiouvilleDef_66 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorLiouvilleDef_136 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨tensorLiouvilleDef_158 r1 r2 p1 p2 N, (tensorLiouvilleDef_158 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def tensorLiouvilleDef_94 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨tensorLiouvilleDef_66 r1 r2 p1 p2 N, (tensorLiouvilleDef_66 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem tensor_liouville_eq_lem_316 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    tensorLiouvilleDef_136 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem tensor_liouville_eq_lem_198 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    tensorLiouvilleDef_94 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem tensor_liouville_eq_lem_342 {N ℓ : ℕ} (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) (m : ℕ) (y : X N ℓ) :
    tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (h_step_hyp_20498.lam m) i
  · funext i
    show (tensorLiouvilleDef_176 π h_step_hyp_20498).nu_2 m y.2 (Fin.castAdd h_step_hyp_20498.p i) = π.nu_2 m y.2 i
    rw [tensor_liouville_eq_lem_292]
    exact Fin.append_left _ _ i

theorem tensor_liouville_eq_lem_826 {N ℓ : ℕ} (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) (m : ℕ) (y : X N ℓ) :
    tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y) = h_step_hyp_20498.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (h_step_hyp_20498.lam m) i
  · funext i
    show (tensorLiouvilleDef_176 π h_step_hyp_20498).nu_2 m y.2 (Fin.natAdd π.p i) = h_step_hyp_20498.nu_2 m y.2 i
    rw [tensor_liouville_eq_lem_292]
    exact Fin.append_right _ _ i

theorem tensor_liouville_prop_lem_208 {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ) (h1 : ConvexMeasureNs1540 T π S)
    (h2 : ConvexMeasureNs1540 T h_step_hyp_20498 S) : ConvexMeasureNs1540 T (tensorLiouvilleDef_176 π h_step_hyp_20498) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 matrix_linear_eq_zero_lem_508 x hx
  have a := hm1 x hx
  have b := matrix_linear_eq_zero_lem_508 x hx
  rw [tensor_liouville_eq_lem_292]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem tensor_liouville_eq_lem_192 {N ℓ s : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (π h_step_hyp_20498 : ConvexMeasureNs1122 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : IsCoreArithmeticPropPred16 T S s π A P) (h_step_hyp_352 : ConvexMeasureNs1540 T h_step_hyp_20498 S) :
    IsCoreArithmeticPropPred16 T S s (tensorLiouvilleDef_176 π h_step_hyp_20498) A (fun j w => P j (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, tensor_liouville_prop_lem_208 T S π h_step_hyp_20498 hA h_step_hyp_352, fun j => ?_⟩
  obtain ⟨han, h_lin_indep_not_hyp, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N).analyticAt 0)
  · have ht : Tendsto (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N) (𝓝 0) (𝓝 0) := by
      simpa using (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N).continuous.tendsto 0
    refine (ht.eventually h_lin_indep_not_hyp).mono fun w hw => ?_
    simp only [tensor_liouville_eq_lem_316] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have h_step_hyp_24144 := tensor_liouville_eq_lem_342 (N := N) π h_step_hyp_20498 m x
    refine ⟨by beta_reduce; rw [h_step_hyp_24144]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra h_step_hyp_410
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt h_step_hyp_410]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m x)) := h_step_hyp_24144 ▸ hd.hasFDerivAt
    have hh := (hg.comp ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m x) (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have core_arithmetic_eq_lem_15176 := congrArg (fun L => L ((0, 0, A.symm (coreArithmeticDef_1900 N j)) : (tensorLiouvilleDef_176 π h_step_hyp_20498).W N)) hh
    exact core_arithmetic_eq_lem_15176.symm.trans h0

theorem tensor_liouville_prop_lem_82 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 N ℓ} (h : Base T S) (hs : ArtinGaloisNs1778 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, core_arithmetic_prop_lem_3008 h hs⟩

theorem tensor_liouville_prop_lem_160 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsCoreArithmeticPropPred16 T S s π A P) (hs : ArtinGaloisNs1778 S' S) : IsCoreArithmeticPropPred16 T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => core_arithmetic_prop_lem_3008 (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, core_arithmetic_prop_lem_3008 (h3 j).2.2.2 hs⟩⟩

theorem cont_eq_lem_192 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have h_eq_hyp_2426 : Continuous fun E : Fin ℓ → ℂ => π.nu_2 m E := by
    refine continuous_pi fun j => ?_
    simp only [ConvexMeasureNs1122.nu_2, complexAnalyticDef_42]
    fun_prop
  exact continuous_const.prodMk ((h_eq_hyp_2426.comp continuous_snd).prodMk continuous_fst)

theorem tensor_liouville_eventually_of_tendsto_lem_6 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : ConvexMeasureNs1540 T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    ArtinGaloisNs2186 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_step_hyp_15360⟩ := hB
  have h1 : ∀ᶠ m in PolynomialRingsNs2228, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.tendsto_eventually_lem_16 ε hε
  have h2 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, h_step_hyp_15360, hA 1] with m hm1 matrix_linear_eq_zero_lem_508 prop_fld_212 h_le_hyp_3382 h_dvd_hyp_100 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [ConvexMeasureNs1122.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((h_dvd_hyp_100 x hx).trans_lt prop_fld_212) ((h_le_hyp_3382 x hx).trans_lt matrix_linear_eq_zero_lem_508))
  exact Filter.mem_of_superset ((cont_eq_lem_192 π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem sum_eq_lem_20 {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (coreArithmeticDef_2274 : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (matrix_linear_mem_lem_2216 : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have h_eq_hyp_7670 : ∀ y, G d y = 1 := fun y => by simp [G]
  have h_cont_hyp_150 : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using matrix_linear_mem_lem_2216 ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, h_eq_hyp_7670, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have h_not_hyp_190 : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [h_eq_hyp_7670] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, h_not_hyp_190⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact h_not_hyp_190 (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have h_frequently_hyp : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((coreArithmeticDef_2274.and hz).mono fun y h12 coeff_ne_zero_of_val_lem => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ coeff_ne_zero_of_val_lem)
  have h_ne_zero_hyp_124 : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (h_cont_hyp_150 (e + k)).mul (hFc.pow k)
  have h_step_hyp_45232 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have h_step_hyp_26470 : G e x = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ y in 𝓝 x, H y ≠ 0 := h_ne_zero_hyp_124.eventually_ne (by rw [h_step_hyp_45232]; exact coeff_ne_zero_of_val_lem)
    obtain ⟨y, hy1, hy2⟩ := (h_frequently_hyp.and_eventually (matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have h_lt_hyp_420 : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, h_eq_hyp_7670] at h_step_hyp_26470
      exact one_ne_zero h_step_hyp_26470
  have hG : G e = g ⟨e, h_lt_hyp_420⟩ := by
    funext y
    simp [G, h_lt_hyp_420]
  refine ⟨⟨e, h_lt_hyp_420⟩, ?_, ?_⟩
  · rw [← hG]; exact h_step_hyp_26470
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem tensor_liouville_eq_of_tendsto_lem_12 {α : Type} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : CoreArithmeticStruct102 α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : ContainsSpecialLinear T S) (hQ : ArtinGaloisNs2186 S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : CoreArithmeticStruct102 α, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ ArtinGaloisNs2186 S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, h_le_hyp_11780⟩ := hS
  let coreArithmeticDef_2402 : Fin d → CoreArithmeticStruct102 α := fun i m => (S m).filter (fun x => Q m x i)
  have val_fld_5822 : ∀ᶠ m in PolynomialRingsNs2228, 1 ≤ T m := hT.eventually_ge_atTop 1
  have h_step_hyp_26526 : ∀ᶠ m in PolynomialRingsNs2228, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∃ i, (S m).card ≤ d * (coreArithmeticDef_2402 i m).card := by
    filter_upwards [hQ, h_le_hyp_11780, val_fld_5822] with m hm h_le_hyp_3248 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le h_le_hyp_3248
    have coeff_ne_zero_of_val_lem : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => coreArithmeticDef_2402 i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (coreArithmeticDef_2402 i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_sum_hyp_116 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (coreArithmeticDef_2402 i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ h_sum_hyp_116
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in PolynomialRingsNs2228, (S m).card ≤ d * (coreArithmeticDef_2402 i m).card := by
    by_contra hcon
    have h_eventually_hyp_128 : ∀ i, ¬ ∀ᶠ m in PolynomialRingsNs2228, (S m).card ≤ d * (coreArithmeticDef_2402 i m).card := fun i h => hcon ⟨i, h⟩
    have core_arithmetic_eq_lem_7230 : ∀ᶠ m in PolynomialRingsNs2228, ∀ i, ¬ ((S m).card ≤ d * (coreArithmeticDef_2402 i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (h_eventually_hyp_128 i)
    obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := (hcov.and core_arithmetic_eq_lem_7230).exists
    obtain ⟨i, hi⟩ := hm1
    exact matrix_linear_eq_zero_lem_508 i hi
  refine ⟨i, coreArithmeticDef_2402 i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, h_le_hyp_11780, val_fld_5822, h_step_hyp_26526] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h_eq_hyp_8490 : ((S m).card : ℝ) ≤ d * (coreArithmeticDef_2402 i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (coreArithmeticDef_2402 i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (coreArithmeticDef_2402 i m).card := h_eq_hyp_8490
      _ ≤ T m ^ (η / 2) * (coreArithmeticDef_2402 i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem tensor_liouville_eq_lem_530 : TensorLiouvilleNs66.F.IsComplexAnalyticEqPred16 := by
  intro h_step_hyp_38338 h_step_hyp_31614 h_step_hyp_1438 h_step_hyp_8534 h_step_hyp_57950 h_step_hyp_31012 N ℓ s T hT S π A P f val_fld_6034 h_exists_hyp_322 h_step_hyp_20566 hf h_mem_hyp_1824
  obtain ⟨h_step_hyp_20498, h_step_hyp_17788, h_step_hyp_352, h_coeff_eq_hyp_20, γ, hγ, h_step_hyp_11990⟩ := hf
  have h_eq_hyp_2848 := tensor_liouville_eq_lem_192 T S π h_step_hyp_20498 A P h_step_hyp_20566 h_step_hyp_352
  have h_step_hyp_34548 : ConvexMeasureNs1540 T (tensorLiouvilleDef_176 π h_step_hyp_20498) S := h_eq_hyp_2848.2.1
  have h_step_hyp_48670 : AnalyticAt ℂ (fun w : (tensorLiouvilleDef_176 π h_step_hyp_20498).W N => h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N w)) 0 := by
    have h0 : AnalyticAt ℂ h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N 0) := by rw [map_zero]; exact h_coeff_eq_hyp_20
    exact h0.comp ((tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N).analyticAt 0)
  obtain ⟨d, c, hc, coreArithmeticDef_2274⟩ := h_step_hyp_1438 _ _ _ _ A _
    ⟨h_eq_hyp_2848.1, fun j => ⟨(h_eq_hyp_2848.2.2 j).1, (h_eq_hyp_2848.2.2 j).2.1, (h_eq_hyp_2848.2.2 j).2.2.1⟩⟩ _ h_step_hyp_48670
  have matrix_linear_exists_lem_288 : ArtinGaloisNs2186 S (fun m x => ∃ i : Fin d, c i ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y) ≠ 0) := by
    have e1 := tensor_liouville_eventually_of_tendsto_lem_6 T hT S (tensorLiouvilleDef_176 π h_step_hyp_20498) _ h_exists_hyp_322 h_step_hyp_34548 coreArithmeticDef_2274
    have e2 := tensor_liouville_eventually_of_tendsto_lem_6 T hT S (tensorLiouvilleDef_176 π h_step_hyp_20498)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (tensorLiouvilleDef_176 π h_step_hyp_20498).W N => h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N w)) w) h_exists_hyp_322 h_step_hyp_34548
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        h_step_hyp_48670.eventually_analyticAt)
    filter_upwards [e1, e2, h_step_hyp_11990, h_mem_hyp_1824] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨h_step_hyp_47502, h_step_hyp_5484⟩ := (h2 x hx).self_of_nhds
    have hca := (cont_eq_lem_192 (N := N) (tensorLiouvilleDef_176 π h_step_hyp_20498) m).continuousAt (x := x)
    refine sum_eq_lem_20 x (PolynomialRingsNs988 π P m) d (fun i y => c i ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y))
      (fun y => h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy h_step_hyp_43908
      have h_step_hyp_23522 : ∀ j, P j (π.arg m y) = 0 := h_step_hyp_43908
      exact hy fun j => by
        show P j (tensorLiouvilleDef_136 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y)) = 0
        rw [tensor_liouville_eq_lem_342]
        exact h_step_hyp_23522 j
    · have h_eq_hyp_5202 : ∀ᶠ y in 𝓝[PolynomialRingsNs988 π P m] x,
          f m y = γ m * h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, tensor_liouville_eq_lem_826]
      exact hfr.mp (h_eq_hyp_5202.mono fun y hy coeff_ne_zero_of_val_lem h0 => coeff_ne_zero_of_val_lem (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show h_step_hyp_17788 (tensorLiouvilleDef_94 π.r h_step_hyp_20498.r π.p h_step_hyp_20498.p N ((tensorLiouvilleDef_176 π h_step_hyp_20498).arg m x)) = 0
      rw [tensor_liouville_eq_lem_826]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact h_step_hyp_5484.continuousAt.comp hca
    · exact fun i => (h_step_hyp_47502 i).continuousAt.comp hca
  obtain ⟨i, S', hsub, h_step_hyp_33912, h_step_hyp_27716⟩ := tensor_liouville_eq_of_tendsto_lem_12 T hT S d _ val_fld_6034 matrix_linear_exists_lem_288
  obtain ⟨S'', h_step_hyp_17030, h_step_hyp_28970, hres⟩ := h_step_hyp_8534 h_step_hyp_57950 N ℓ s T hT S' (tensorLiouvilleDef_176 π h_step_hyp_20498) A _ (c i) h_step_hyp_33912
    (tensor_liouville_prop_lem_82 h_exists_hyp_322 hsub) (tensor_liouville_prop_lem_160 h_eq_hyp_2848 hsub) (hc i).1 (hc i).2 h_step_hyp_27716
  exact ⟨S'', fun m => (h_step_hyp_17030 m).trans (hsub m), h_step_hyp_28970, hres⟩

end

end TensorLiouvilleNs66.F.TensorLiouvilleNs116
