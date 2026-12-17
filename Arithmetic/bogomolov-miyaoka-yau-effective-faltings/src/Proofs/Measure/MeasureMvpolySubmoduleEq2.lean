import Proofs.Convex.ConvexMeasureMvpolyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs3003

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

omit [TopologicalSpace X] in
private theorem aux_eq_lem_14979 (f : X → ℂ) (x : X) : aux_sym_273 (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
  simp [aux_sym_273, aux_sym_1914]

omit [TopologicalSpace X] in
private theorem sum_le_lem_392 {S : Set X} (hS : S.Finite) {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, g x ≤ c) :
    ∑ᶠ x ∈ S, g x ≤ S.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (hS.mem_toFinset.1 hx)

omit [TopologicalSpace X] in
private theorem sum_le_lem_56 {S : Set X} (hS : S.Finite) {g : X → ℝ} (h : ∀ x, 0 ≤ g x) {x : X} (hx : x ∈ S) :
    g x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS]
  exact Finset.single_le_sum (fun y _ => h y) (hS.mem_toFinset.2 hx)

private theorem aux_le_lem_7814 {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) : max 1 (t / r) * r ≤ 1 + t := by
  rw [max_mul_of_nonneg _ _ hr.le, div_mul_cancel₀ _ hr.ne', one_mul]
  exact max_le (by linarith) (by linarith)

theorem eq_zero_of_mvpoly_complex_lem_12 (sh : mvpolyComplexDerivDef_4) (be : mvpolyComplexDistDef) (hU : U.mvpolyEvalDef_9) {m : ℕ} {f : X → ℂ}
    (hf : f ∈ U.aux_decl_379 ((m : ℝ) • U.α)) {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) {C : ℝ}
    (h : ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.aux_sym_124 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ (m + 1)) : f = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ).mem_nhds hξ))
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hf.2.1 x hx
  set t := ‖U.p x - ξ‖ with ht
  set K := (U.aux_sym_377 : ℝ) * C ^ 2 * (1 + t) ^ (2 * m) with hK
  have key : ∀ r, 0 < r → r < r₀ → r ≤ 1 → ‖f x‖ ^ 2 ≤ K * r ^ 2 := by
    intro r hr hr₁ hr₂
    have hb := be n X U Unit (fun _ => f) m ξ r (U.aux_sym_377 * (C ^ 2 * r ^ (2 * m + 2))) hU (fun _ => hf) hr
      (fun ζ hζ => by
        obtain ⟨h₁, h₂⟩ := hball ζ (closedBall_subset_ball hr₁ hζ)
        refine ⟨h₂, ?_⟩
        rw [← (sh n X U hU).2.1 ζ h₂]
        refine sum_le_lem_392 (hU.2.2.2 ζ) fun y hy => ?_
        rw [aux_eq_lem_14979]
        have h₃ : ‖ζ - ξ‖ ≤ r := mem_closedBall_iff_norm.1 hζ
        calc ‖f y‖ ^ 2 ≤ (|C| * r ^ (m + 1)) ^ 2 := by
              gcongr
              exact (h₁ y hy).trans (by gcongr; exact le_abs_self C)
          _ = C ^ 2 * r ^ (2 * m + 2) := by rw [mul_pow, sq_abs]; ring) (U.p x)
    have h₁ := sum_le_lem_56 (hU.2.2.2 (U.p x)) (g := aux_sym_273 fun _ : Unit => f) (fun y => aux_sym_6697 _)
      (x := x) ⟨hx, rfl⟩
    rw [aux_eq_lem_14979] at h₁
    calc ‖f x‖ ^ 2 ≤ _ := h₁.trans hb
      _ = U.aux_sym_377 * C ^ 2 * (max 1 (t / r) * r) ^ (2 * m) * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := by
        have := aux_le_lem_7814 hr hr₂ (norm_nonneg (U.p x - ξ))
        rw [hK]
        gcongr
  have lim : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => K * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₀ : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
    exact key r hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.le.trans (min_le_right _ _))
  simpa using le_antisymm h₀ (sq_nonneg _)

theorem submodule_complex_le_lem_4 (sh : mvpolyComplexDerivDef_4) (aux_sym_9440 : AuxNs1467) (be : mvpolyComplexDistDef) (aux_sym_641 : submoduleComplexDef_8) (hU : U.mvpolyEvalDef_9) (m : ℕ) :
    Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 ((m : ℝ) • U.α))) ∧
      dim (U.aux_decl_379 ((m : ℝ) • U.α)) ≤ U.aux_sym_377 * (m + n).choose n := by
  obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hU.1
  have hA : ∀ f ∈ Submodule.span ℂ (U.aux_decl_379 ((m : ℝ) • U.α)), f ∈ U.aux_decl_379 ((m : ℝ) • U.α) := fun f hf => by
    rw [← (aux_sym_9440 n X U hU).2.2.1]
    exact hf
  obtain ⟨l, hl⟩ := aux_sym_641 n (m + 1) X U _ ξ hU hξ fun f hf => (hA f hf).1
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨C, hC⟩ := hl f hf
    exact Subtype.ext (eq_zero_of_mvpoly_complex_lem_12 sh be hU (hA f.1 f.2) hξ hC)
  refine ⟨Module.Finite.of_injective l inj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fin_fun, show m + 1 + n - 1 = m + n by omega] at this

end AuxNs3003

end aux_sym_5167.aux_sym_7962.AuxNs362
