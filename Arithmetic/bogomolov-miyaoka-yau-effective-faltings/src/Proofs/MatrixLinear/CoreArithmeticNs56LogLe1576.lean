import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
private lemma log_le_lem_1576 (U : MatrixLinearNs626 X n) (x : X) : 0 ≤ U.α x := by
  unfold MatrixLinearNs626.α
  apply Real.log_nonneg
  have : 0 ≤ matrixNormSumDef (U.p x) := by simp only [Hyperbolic.matrixNormSumDef]; positivity
  linarith

private lemma matrix_linear_subset_lem_52 (U : MatrixLinearNs626 X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.matrix_linear_eventually_lem_2 φ ⊆ U.matrix_linear_eventually_lem_2 ψ := by
  intro f hf
  obtain ⟨h₁, h₂, h₃⟩ := hf
  refine ⟨h₁, h₂, lt_of_le_of_lt (MeasureTheory.lintegral_mono fun ξ =>
    ENNReal.tsum_le_tsum fun x => ?_) h₃⟩
  simp only
  gcongr
  exact h x

private lemma matrix_linear_subset_lem_34 (U : MatrixLinearNs626 X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.core_arithmetic_eq_lem_244 φ ⊆ U.core_arithmetic_eq_lem_244 ψ := by
  intro f hf
  obtain ⟨h₁, h₂, C, hC⟩ := hf
  refine ⟨h₁, h₂, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x)) (le_max_right _ _)

omit [TopologicalSpace X] in
private lemma matrix_linear_le_of_submodule_lem_94 {A B : Set (X → ℂ)} (h : A ⊆ B) (hB : Module.Finite ℂ (Submodule.span ℂ B)) :
    dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono h)

private lemma matrix_linear_le_of_mvpoly_poly_lem_46 (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (E : ℕ)
    (h : ∀ f ∈ U.matrix_linear_eventually_lem_2 φ, (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.core_arithmetic_eq_lem_244 ψ)
    (hfin : Module.Finite ℂ (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 ψ))) : dim (U.matrix_linear_eventually_lem_2 φ) ≤ dim (U.core_arithmetic_eq_lem_244 ψ) := by
  set D : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E
  let M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ D
  have hM : ∀ f, M f = fun x => D x * f x := fun f => rfl
  have hmaps : ∀ f ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ), M f ∈ Submodule.span ℂ (U.core_arithmetic_eq_lem_244 ψ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (by rw [hM]; exact h g hg)
    | zero => simp
    | add g g' _ _ hg hg' => rw [map_add]; exact Submodule.add_mem _ hg hg'
    | smul a g _ hg => rw [map_smul]; exact Submodule.smul_mem _ a hg
  have witt_subspace_eq_zero_lem_174 : ∀ f ∈ Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ), ∀ x ∉ U.Ω, f x = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hg.2.1
    | zero => simp
    | add g g' _ _ hg hg' => intro x hx; simp [hg x hx, hg' x hx]
    | smul a g _ hg => intro x hx; simp [hg x hx]
  let L : Submodule.span ℂ (U.matrix_linear_eventually_lem_2 φ) →ₗ[ℂ] Submodule.span ℂ (U.core_arithmetic_eq_lem_244 ψ) :=
    LinearMap.codRestrict _ (M.domRestrict _) fun f => hmaps f.1 f.2
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun f hf => ?_
    have hf' : M f.1 = 0 := congrArg Subtype.val hf
    ext x
    by_cases hx : x ∈ U.Ω
    · have hD : D x ≠ 0 := pow_ne_zero E (hU.2.1 x hx)
      have := congrFun hf' x
      rw [hM] at this
      simpa [hD] using this
    · simpa using witt_subspace_eq_zero_lem_174 f.1 f.2 x hx
  exact LinearMap.finrank_le_finrank_of_injective hL

private lemma deriv_eq_lem_306 {U : MatrixLinearNs626 X n} {φ ψ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) (hψ : U.ConvexMeasureAlgebraNs ψ) :
    U.ConvexMeasureAlgebraNs (φ + ψ) :=
  Submodule.add_mem _ hφ hψ

private lemma submodule_eq_lem_34 {U : MatrixLinearNs626 X n} (c : ℝ) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) : U.ConvexMeasureAlgebraNs (c • φ) :=
  Submodule.smul_mem _ c hφ

private lemma submodule_le_lem_212 (hL : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) : U.ConvexMeasureAlgebraNs U.α :=
  Submodule.subset_span (hL.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.1

private lemma matrix_linear_le_lem_1326 (hL : CoreArithmeticNs134) {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ψ : X → ℝ}
    (hψ : U.ConvexMeasureAlgebraNs ψ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • ψ)) : ℝ) / s ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := ((hL.val_fld_2340 (n + 1) X U hU).2 ψ hψ).2.2.2.2
  refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [div_le_iff₀ hpos, mul_assoc]
  gcongr
  exact hC s hs

private lemma matrix_linear_le_lem_452 {U : MatrixLinearNs626 X (n + 1)} {ψ : X → ℝ} :
    ∀ᶠ s : ℝ in atTop, 0 ≤ ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • ψ)) : ℝ) / s ^ (n + 1) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  positivity

private lemma matrix_linear_le_lem_1480 (hL : CoreArithmeticNs134) (hA : IsMatrixLinearExistsPred442) {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ χ : X → ℝ} {c : ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) (hχ : U.ConvexMeasureAlgebraNs χ)
    (h : ∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • φ + χ))) : c ≤ U.convex_measure_eq_lem_7024 φ := by
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U χ hU hχ
  have hα := submodule_le_lem_212 hL hU
  unfold MatrixLinearNs626.convex_measure_eq_lem_7024
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.ConvexMeasureAlgebraNs (φ + (ε : ℝ) • U.α) := deriv_eq_lem_306 hφ (submodule_eq_lem_34 _ hα)
  refine le_limsup_of_frequently_le ?_ (matrix_linear_le_lem_1326 hL hU hψ)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ (c₀ : ℝ) ≤ s * ε := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((c₀ : ℝ) / ε)] with s h₁ h₂
    exact ⟨h₁, (div_le_iff₀ hε).1 h₂⟩
  refine (h.and_eventually matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun s ⟨hs, h₁, h₂⟩ => ?_
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [le_div_iff₀ hpos]
  have d₁ := (hc₀ (s • φ) (submodule_eq_lem_34 s hφ) 1 ⟨by norm_num, le_rfl⟩).1
  rw [one_smul] at d₁
  have d₂ : dim (U.matrix_linear_eventually_lem_2 (s • φ + (c₀ : ℝ) • U.α)) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε : ℝ) • U.α))) := by
    refine matrix_linear_le_of_submodule_lem_94 (matrix_linear_subset_lem_52 U fun x => ?_)
      ((hL.val_fld_2340 (n + 1) X U hU).2 _ (submodule_eq_lem_34 s hψ)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := log_le_lem_1576 U x
    nlinarith
  have d : (dim (U.matrix_linear_eventually_lem_2 (s • φ + χ)) : ℝ) ≤ dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε : ℝ) • U.α))) := by
    exact_mod_cast d₁.trans d₂
  calc c * s ^ (n + 1) ≤ _ := hs
    _ ≤ _ := by gcongr

private lemma matrix_linear_le_lem_284 (hL : CoreArithmeticNs134) (hA : IsMatrixLinearExistsPred442) {U : MatrixLinearNs626 X (n + 1)} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    {c : ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) (hc : c < U.convex_measure_eq_lem_7024 φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (φ + ε • U.α))) := by
  by_cases hc0 : c ≤ 0
  · refine Frequently.of_forall fun k => le_trans ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
  replace hc0 : 0 < c := not_le.1 hc0
  have hα := submodule_le_lem_212 hL hU
  have hψ : U.ConvexMeasureAlgebraNs (φ + (ε / 2) • U.α) := deriv_eq_lem_306 hφ (submodule_eq_lem_34 _ hα)
  have hvol : U.convex_measure_eq_lem_7024 φ ≤ limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε / 2) • U.α))) : ℝ) / s ^ (n + 1)) atTop := by
    unfold MatrixLinearNs626.convex_measure_eq_lem_7024
    refine ciInf_le ⟨0, fun y hy => ?_⟩ (⟨ε / 2, half_pos hε⟩ : Ioi (0 : ℝ))
    obtain ⟨δ, rfl⟩ := hy
    exact le_limsup_of_frequently_le matrix_linear_le_lem_452.frequently
      (matrix_linear_le_lem_1326 hL hU (deriv_eq_lem_306 hφ (submodule_eq_lem_34 _ hα)))
  have hfr := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le atTop matrix_linear_le_lem_452) (hc.trans_le hvol)
  obtain ⟨E, c₁, hP⟩ := hL.pointwise (n + 1) X U (Fin 2) ![φ, U.α] hU
    (by intro i; fin_cases i <;> simpa)
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U φ hU hφ
  have hfin : ∀ w, U.ConvexMeasureAlgebraNs w → Module.Finite ℂ (Submodule.span ℂ (U.core_arithmetic_eq_lem_244 w)) := fun w hw =>
    ((hL.val_fld_2340 (n + 1) X U hU).2 w hw).2.1
  rw [frequently_atTop]
  intro a
  obtain ⟨s, hs, hcs⟩ := frequently_atTop.1 hfr (max (a : ℝ) (max 1 (2 * (c₁ + c₀ + ε) / ε)))
  have hs₁ : 1 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
  have hs₂ : 2 * (c₁ + c₀ + ε) / ε ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hs₃ : (a : ℝ) ≤ s := le_trans (le_max_left _ _) hs
  have hs0 : 0 ≤ s := by linarith
  set k := ⌊s⌋₊ with hk
  have hk₁ : (k : ℝ) ≤ s := Nat.floor_le hs0
  have hk₂ : s < k + 1 := Nat.lt_floor_add_one s
  refine ⟨k, Nat.le_floor hs₃, ?_⟩
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [lt_div_iff₀ hpos] at hcs
  have hmem : s • (φ + (ε / 2) • U.α) ∈ Submodule.span ℝ (range ![φ, U.α]) := by
    refine Submodule.smul_mem _ s (Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)))
  have hψ₁ : U.ConvexMeasureAlgebraNs (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α) :=
    deriv_eq_lem_306 (submodule_eq_lem_34 s hψ) (submodule_eq_lem_34 _ hα)
  have d₁ : dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε / 2) • U.α))) ≤ dim (U.core_arithmetic_eq_lem_244 (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) :=
    matrix_linear_le_of_mvpoly_poly_lem_46 U hU E (hP _ hmem) (hfin _ hψ₁)
  set φ'' : X → ℝ := (k : ℝ) • φ + (s * (ε / 2) + c₁) • U.α
  have h_step_hyp_36034 : U.ConvexMeasureAlgebraNs φ'' := deriv_eq_lem_306 (submodule_eq_lem_34 _ hφ) (submodule_eq_lem_34 _ hα)
  have ht : s - k ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have d₂ := (hc₀ φ'' h_step_hyp_36034 (s - k) ht).2
  have d₃ : dim (U.core_arithmetic_eq_lem_244 (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) ≤ dim (U.core_arithmetic_eq_lem_244 (φ'' + (s - k) • φ)) := by
    refine matrix_linear_le_of_submodule_lem_94 (matrix_linear_subset_lem_34 U fun x => le_of_eq ?_)
      (hfin _ (deriv_eq_lem_306 h_step_hyp_36034 (submodule_eq_lem_34 _ hφ)))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h_step_hyp_28846 : dim (U.core_arithmetic_eq_lem_244 (φ'' + (c₀ : ℝ) • U.α)) ≤ dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (φ + ε • U.α))) := by
    refine matrix_linear_le_of_submodule_lem_94 (matrix_linear_subset_lem_34 U fun x => ?_)
      (hfin _ (submodule_eq_lem_34 _ (deriv_eq_lem_306 hφ (submodule_eq_lem_34 _ hα))))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := log_le_lem_1576 U x
    have h1 : s * (ε / 2) + c₁ + c₀ ≤ k * ε := by
      have : 2 * (c₁ + c₀ + ε) ≤ s * ε := (div_le_iff₀ hε).1 hs₂
      nlinarith
    nlinarith
  have d : (dim (U.matrix_linear_eventually_lem_2 (s • (φ + (ε / 2) • U.α))) : ℝ) ≤ dim (U.core_arithmetic_eq_lem_244 ((k : ℝ) • (φ + ε • U.α))) := by
    exact_mod_cast d₁.trans (d₃.trans (d₂.trans h_step_hyp_28846))
  have matrix_linear_exists_of_surj_lem : c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := by
    gcongr
  calc c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := matrix_linear_exists_of_surj_lem
    _ ≤ _ := hcs.le
    _ ≤ _ := by gcongr

theorem matrix_linear_eq_lem_9670 : IsMatrixLinearEqPred102 := by
  intro hL hA n X _ U φ c hU hφ
  exact ⟨fun χ hχ h => matrix_linear_le_lem_1480 hL hA hU hφ hχ h, fun hc ε hε => matrix_linear_le_lem_284 hL hA hU hφ hc hε⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs56
