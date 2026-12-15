import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.TensorLiouvilleJoinNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F

theorem tendsto_eq_lem_416 (ρ : ℕ → ℂ) (h : ∀ᶠ m in PolynomialRingsNs2228, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ PolynomialRingsNs2228 (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def tensorLiouvilleDef_20 (ℓ : ℕ) : ConvexMeasureNs1122 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  coprime_ne_zero_lem_8 := fun _ j => j.elim0
  tendsto_eventually_lem_16 := tendsto_const_nhds

theorem tensor_liouville_prop_of_tendsto_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) :
    ConvexMeasureNs1540 T (tensorLiouvilleDef_20 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def contDef_12 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def tendstoDef_18 {ℓ : ℕ} (π₁ π₂ : ConvexMeasureNs1122 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0)) : ConvexMeasureNs1122 ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  coprime_ne_zero_lem_8 m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.coprime_ne_zero_lem_8 m i
    | right i => simpa [Fin.append_right] using π₂.coprime_ne_zero_lem_8 m i
  tendsto_eventually_lem_16 := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.tendsto_eventually_lem_16 i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.tendsto_eventually_lem_16 i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : ConvexMeasureNs1122 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ PolynomialRingsNs2228 (𝓝 0))

theorem tensor_liouville_eq_lem_152 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (tendstoDef_18 π₁ π₂ μ hμ).nu_2 m E (Fin.castAdd π₂.p j) = π₁.nu_2 m E j := by
  simp [ConvexMeasureNs1122.nu_2, tendstoDef_18, Fin.append_left]

theorem tensor_liouville_eq_lem_206 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (tendstoDef_18 π₁ π₂ μ hμ).nu_2 m E (Fin.natAdd π₁.p j) = π₂.nu_2 m E j := by
  simp [ConvexMeasureNs1122.nu_2, tendstoDef_18, Fin.append_right]

theorem tensor_liouville_prop_lem_106 (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (h₁ : ConvexMeasureNs1540 T π₁ S) (h₂ : ConvexMeasureNs1540 T π₂ S) :
    ConvexMeasureNs1540 T (tendstoDef_18 π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [tensor_liouville_eq_lem_152]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [tensor_liouville_eq_lem_206]; exact (norm_le_pi_norm _ j).trans b

def contDef_10 : (tendstoDef_18 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def contDef_38 : (tendstoDef_18 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def contDef_6 : (tendstoDef_18 π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem tensor_liouville_eq_lem_90 (m : ℕ) (y : X N ℓ) :
    contDef_10 π₁ π₂ μ hμ ((tendstoDef_18 π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [contDef_10, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ConvexMeasureNs1122.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [tendstoDef_18, Fin.append_left]
  · funext j
    exact tensor_liouville_eq_lem_152 π₁ π₂ μ hμ m y.2 j

theorem tensor_liouville_eq_lem_724 (m : ℕ) (y : X N ℓ) :
    contDef_38 π₁ π₂ μ hμ ((tendstoDef_18 π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [contDef_38, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ConvexMeasureNs1122.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [tendstoDef_18, Fin.append_left, Fin.append_right]
  · funext j
    exact tensor_liouville_eq_lem_206 π₁ π₂ μ hμ m y.2 j

theorem tensor_liouville_eq_lem_576 (m : ℕ) (y : X N ℓ) :
    contDef_6 π₁ π₂ μ hμ ((tendstoDef_18 π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [contDef_6, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ConvexMeasureNs1122.arg]
  simp [tendstoDef_18, Fin.append_right]

theorem tensor_liouville_eq_lem_644 {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (tendstoDef_18 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem tensor_liouville_eq_lem_820 {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (tendstoDef_18 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem tensor_liouville_eq_lem_406 : TensorLiouvilleNs66.F.IsTendstoEqPred16 := by
  intro N ℓ T hT S
  refine ⟨⟨tensorLiouvilleDef_20 ℓ, fun _ => 1, tensor_liouville_prop_of_tendsto_lem T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨tensorLiouvilleDef_20 ℓ, contDef_12 (tensorLiouvilleDef_20 ℓ) N i, tensor_liouville_prop_of_tendsto_lem T hT S, (contDef_12 (tensorLiouvilleDef_20 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [contDef_12, ConvexMeasureNs1122.arg]

theorem tensor_liouville_eventually_lem_78 : TensorLiouvilleNs66.F.IsTendstoEqPred12 := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_hyp_1824⟩
  by_cases h0 : ∀ᶠ m in PolynomialRingsNs2228, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have coeff_ne_zero_of_val_lem : ∀ᶠ m in PolynomialRingsNs2228, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [coeff_ne_zero_of_val_lem, h_mem_hyp_1824] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem tendsto_eq_lem_418 : TensorLiouvilleNs66.F.IsTendstoEqPred10 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_mem_hyp_1934, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_step_hyp_56032, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) PolynomialRingsNs2228 (𝓝 0) := tendsto_const_nhds
  refine ⟨tendstoDef_18 π₁ π₂ _ hμ, fun w => Φ₁ (contDef_10 π₁ π₂ _ hμ w) * Φ₂ (contDef_38 π₁ π₂ _ hμ w),
    tensor_liouville_prop_lem_106 π₁ π₂ _ hμ T S hA₁ hA₂,
    (tensor_liouville_eq_lem_644 π₁ π₂ _ hμ hΦ₁ _).mul (tensor_liouville_eq_lem_820 π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (h_mem_hyp_1934 m) (h_step_hyp_56032 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [tensor_liouville_eq_lem_90, tensor_liouville_eq_lem_724] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem tensor_liouville_prop_of_norm_lem {N ℓ : ℕ} (T : ℕ → ℝ) (S : ArtinGaloisNs56 N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : ConvexMeasureNs1122 ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : ConvexMeasureNs1122 ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : ConvexMeasureNs1540 T π₁ S) (hA₂ : ConvexMeasureNs1540 T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (h_mem_hyp_1934 : ∀ m, γ₁ m ≠ 0)
    (hf : ArtinGaloisNs2186 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : ArtinGaloisNs2186 S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in PolynomialRingsNs2228, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    IsCoreArithmeticExistsPred364 T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := tendsto_eq_lem_416 _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) PolynomialRingsNs2228 (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨tendstoDef_18 π₁ π₂ _ hμ, fun w => Φ₁ (contDef_10 π₁ π₂ _ hμ w) +
      (st + contDef_6 π₁ π₂ _ hμ w) * Φ₂ (contDef_38 π₁ π₂ _ hμ w),
    tensor_liouville_prop_lem_106 π₁ π₂ _ hμ T S hA₁ hA₂,
    (tensor_liouville_eq_lem_644 π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((contDef_6 π₁ π₂ _ hμ).analyticAt 0)).mul
      (tensor_liouville_eq_lem_820 π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, h_mem_hyp_1934, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [tensor_liouville_eq_lem_90, tensor_liouville_eq_lem_724, tensor_liouville_eq_lem_576] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [h_mem_hyp_1934 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem norm_eventually_lem_24 : TensorLiouvilleNs66.F.IsTendstoEqPred14 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, h_mem_hyp_1934, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, h_step_hyp_56032, hg⟩
  by_cases hle : ∀ᶠ m in PolynomialRingsNs2228, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact tensor_liouville_prop_of_norm_lem T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ h_mem_hyp_1934 hf hg hle
  · have hgt : ∀ᶠ m in PolynomialRingsNs2228, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in PolynomialRingsNs2228, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact tensor_liouville_prop_of_norm_lem T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ h_step_hyp_56032 hg hf hle'

def mvpoly_poly_det_exists_lem_2 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def contDef_36 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * mvpoly_poly_det_exists_lem_2 π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem cont_sum_eq_lem_8 {ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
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

theorem tensor_liouville_eq_lem_332 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.nu_2 m y.2 j * mvpoly_poly_det_exists_lem_2 π v.2 j, v.1) := by
  have h_eq_hyp_2426 := hasFDerivAt_pi.2 (cont_sum_eq_lem_8 π m y.2)
  have h_step_hyp_30832 : HasFDerivAt (π.nu_2 m) _ y.2 :=
    h_eq_hyp_2426.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((h_step_hyp_30832.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [ConvexMeasureNs1122.nu_2, complexAnalyticDef_42, mvpoly_poly_det_exists_lem_2]
  ring

theorem cont_eq_lem_192 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := tensor_liouville_eq_lem_332 π m y 0
    exact hL.continuousAt

theorem norm_lt_of_tendsto_lem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) (π : ConvexMeasureNs1122 ℓ)
    (hB : Base T S) (hA : ConvexMeasureNs1540 T π S) (ε : ℝ) (hε : 0 < ε) :
    ArtinGaloisNs2186 S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in PolynomialRingsNs2228, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.tendsto_eventually_lem_16) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [ConvexMeasureNs1122.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem tensor_liouville_eq_lem_560 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + contDef_36 π N v.2 (π.arg m y) =
      (0, fun j => π.nu_2 m y.2 j * mvpoly_poly_det_exists_lem_2 π v.2 j, v.1) := by
  ext <;> simp [contDef_36, ConvexMeasureNs1122.arg]

theorem deriv_eq_lem_746 {N ℓ : ℕ} (π : ConvexMeasureNs1122 ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + contDef_36 π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((contDef_36 π N v.2).analyticAt 0)))

theorem tensor_liouville_eq_lem_744 : TensorLiouvilleNs66.F.IsTendstoDerivEqPred := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, h_mem_hyp_1824⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + contDef_36 π N v.2 w), hA,
    deriv_eq_lem_746 π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [h_mem_hyp_1824, norm_lt_of_tendsto_lem T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (cont_eq_lem_192 π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, h_step_hyp_62280⟩ := tensor_liouville_eq_lem_332 π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, tensor_liouville_eq_lem_560, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    h_step_hyp_62280, smul_eq_mul]

end

end TensorLiouvilleNs66.F.TensorLiouvilleJoinNs
