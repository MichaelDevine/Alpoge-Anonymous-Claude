import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.LinearMapComplexNs2

noncomputable section

open Filter Topology aux_sym_2662.F

theorem aux_lem_21994 (ρ : ℕ → ℂ) (h : ∀ᶠ m in aux_sym_10496, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ aux_sym_10496 (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def aux_decl_421 (ℓ : ℕ) : aux_sym_5591 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  aux_sym_5045 := fun _ j => j.elim0
  aux_sym_4491 := tendsto_const_nhds

theorem of_tendsto_filter_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) :
    aux_sym_7570 T (aux_decl_421 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def auxDef_1924 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def aux_sym_5035 {ℓ : ℕ} (π₁ π₂ : aux_sym_5591 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ aux_sym_10496 (𝓝 0)) : aux_sym_5591 ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  aux_sym_5045 m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.aux_sym_5045 m i
    | right i => simpa [Fin.append_right] using π₂.aux_sym_5045 m i
  aux_sym_4491 := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.aux_sym_4491 i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.aux_sym_4491 i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : aux_sym_5591 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ aux_sym_10496 (𝓝 0))

theorem eq_of_complex_lem_174 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (aux_sym_5035 π₁ π₂ μ hμ).aux_sym_344 m E (Fin.castAdd π₂.p j) = π₁.aux_sym_344 m E j := by
  simp [aux_sym_5591.aux_sym_344, aux_sym_5035, Fin.append_left]

theorem eq_of_complex_lem_224 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (aux_sym_5035 π₁ π₂ μ hμ).aux_sym_344 m E (Fin.natAdd π₁.p j) = π₂.aux_sym_344 m E j := by
  simp [aux_sym_5591.aux_sym_344, aux_sym_5035, Fin.append_right]

theorem aux_lem_13296 (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (h₁ : aux_sym_7570 T π₁ S) (h₂ : aux_sym_7570 T π₂ S) :
    aux_sym_7570 T (aux_sym_5035 π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [eq_of_complex_lem_174]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [eq_of_complex_lem_224]; exact (norm_le_pi_norm _ j).trans b

def aux_sym_1502 : (aux_sym_5035 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def aux_sym_6971 : (aux_sym_5035 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def aux_sym_1314 : (aux_sym_5035 π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem aux_eq_lem_1429 (m : ℕ) (y : X N ℓ) :
    aux_sym_1502 π₁ π₂ μ hμ ((aux_sym_5035 π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [aux_sym_1502, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, aux_sym_5591.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [aux_sym_5035, Fin.append_left]
  · funext j
    exact eq_of_complex_lem_174 π₁ π₂ μ hμ m y.2 j

theorem aux_eq_lem_12323 (m : ℕ) (y : X N ℓ) :
    aux_sym_6971 π₁ π₂ μ hμ ((aux_sym_5035 π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [aux_sym_6971, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, aux_sym_5591.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [aux_sym_5035, Fin.append_left, Fin.append_right]
  · funext j
    exact eq_of_complex_lem_224 π₁ π₂ μ hμ m y.2 j

theorem aux_eq_lem_9816 (m : ℕ) (y : X N ℓ) :
    aux_sym_1314 π₁ π₂ μ hμ ((aux_sym_5035 π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [aux_sym_1314, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, aux_sym_5591.arg]
  simp [aux_sym_5035, Fin.append_right]

theorem complex_analytic_lem_101 {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (aux_sym_5035 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem complex_analytic_lem_125 {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (aux_sym_5035 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem aux_lem_14090 : aux_sym_2662.F.tendstoFilterDef_2 := by
  intro N ℓ T hT S
  refine ⟨⟨aux_decl_421 ℓ, fun _ => 1, of_tendsto_filter_lem T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨aux_decl_421 ℓ, auxDef_1924 (aux_decl_421 ℓ) N i, of_tendsto_filter_lem T hT S, (auxDef_1924 (aux_decl_421 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [auxDef_1924, aux_sym_5591.arg]

theorem aux_lem_27964 : aux_sym_2662.F.complexTendstoFilterDef_2 := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, h_step_23016⟩
  by_cases h0 : ∀ᶠ m in aux_sym_10496, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have aux_sym_8036 : ∀ᶠ m in aux_sym_10496, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [aux_sym_8036, h_step_23016] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem aux_lem_22050 : aux_sym_2662.F.auxDef_3733 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_step_24658, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_step_49616, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) aux_sym_10496 (𝓝 0) := tendsto_const_nhds
  refine ⟨aux_sym_5035 π₁ π₂ _ hμ, fun w => Φ₁ (aux_sym_1502 π₁ π₂ _ hμ w) * Φ₂ (aux_sym_6971 π₁ π₂ _ hμ w),
    aux_lem_13296 π₁ π₂ _ hμ T S hA₁ hA₂,
    (complex_analytic_lem_101 π₁ π₂ _ hμ hΦ₁ _).mul (complex_analytic_lem_125 π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (h_step_24658 m) (h_step_49616 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [aux_eq_lem_1429, aux_eq_lem_12323] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem of_complex_analytic_lem_2 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : aux_sym_5591 ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : aux_sym_5591 ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : aux_sym_7570 T π₁ S) (hA₂ : aux_sym_7570 T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (h_step_24658 : ∀ m, γ₁ m ≠ 0)
    (hf : aux_sym_7508 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : aux_sym_7508 S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in aux_sym_10496, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    complexDef_440 T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := aux_lem_21994 _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) aux_sym_10496 (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨aux_sym_5035 π₁ π₂ _ hμ, fun w => Φ₁ (aux_sym_1502 π₁ π₂ _ hμ w) +
      (st + aux_sym_1314 π₁ π₂ _ hμ w) * Φ₂ (aux_sym_6971 π₁ π₂ _ hμ w),
    aux_lem_13296 π₁ π₂ _ hμ T S hA₁ hA₂,
    (complex_analytic_lem_101 π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((aux_sym_1314 π₁ π₂ _ hμ).analyticAt 0)).mul
      (complex_analytic_lem_125 π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, h_step_24658, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [aux_eq_lem_1429, aux_eq_lem_12323, aux_eq_lem_9816] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [h_step_24658 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem aux_lem_24073 : aux_sym_2662.F.auxDef_5500 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_step_24658, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_step_49616, hg⟩
  by_cases hle : ∀ᶠ m in aux_sym_10496, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact of_complex_analytic_lem_2 T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ h_step_24658 hf hg hle
  · have hgt : ∀ᶠ m in aux_sym_10496, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in aux_sym_10496, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact of_complex_analytic_lem_2 T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ h_step_49616 hg hf hle'

def aux_sym_4684 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def linearMapComplexDef_33 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * aux_sym_4684 π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem complex_deriv_lem_165 {ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem complex_deriv_eq_lem_27 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.aux_sym_344 m y.2 j * aux_sym_4684 π v.2 j, v.1) := by
  have h_step_13830 := hasFDerivAt_pi.2 (complex_deriv_lem_165 π m y.2)
  have h_step_27217 : HasFDerivAt (π.aux_sym_344 m) _ y.2 :=
    h_step_13830.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((h_step_27217.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [aux_sym_5591.aux_sym_344, aux_sym_2758, aux_sym_4684]
  ring

theorem continuous_lem_115 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := complex_deriv_eq_lem_27 π m y 0
    exact hL.continuousAt

theorem norm_lt_of_tendsto_filter_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (hB : Base T S) (hA : aux_sym_7570 T π S) (ε : ℝ) (hε : 0 < ε) :
    aux_sym_7508 S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in aux_sym_10496, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in aux_sym_10496, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in aux_sym_10496, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.aux_sym_4491) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [aux_sym_5591.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem aux_lem_19236 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + linearMapComplexDef_33 π N v.2 (π.arg m y) =
      (0, fun j => π.aux_sym_344 m y.2 j * aux_sym_4684 π v.2 j, v.1) := by
  ext <;> simp [linearMapComplexDef_33, aux_sym_5591.arg]

theorem complex_analytic_lem_124 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + linearMapComplexDef_33 π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((linearMapComplexDef_33 π N v.2).analyticAt 0)))

theorem aux_lem_25518 : aux_sym_2662.F.complexDerivTendstoDef_3 := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, h_step_23016⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + linearMapComplexDef_33 π N v.2 w), hA,
    complex_analytic_lem_124 π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [h_step_23016, norm_lt_of_tendsto_filter_lem T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuous_lem_115 π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, h_step_55136⟩ := complex_deriv_eq_lem_27 π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, aux_lem_19236, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    h_step_55136, smul_eq_mul]

end

end aux_sym_2662.F.LinearMapComplexNs2
