import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma sum_mem_lem_1730 (h_not_hyp_146 : MvpolyPolyConvexStruct) {C : MatrixLinearNs626 X 1} {π : Z → X} (mvpoly_poly_submodule_exists_lem_6 : C.IsMvpolyPolyAbsNeZeroPred2)
    (hpr : MatrixLinearNs54 G π C.Ω) {t : ℂ} (ht : t ∉ InjMvpolyPolyStruct C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.deg_ne_lem → ℂ → Z,
      (∀ i, MatrixStruct46 (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, h_sum_mem_hyp_18, -, -⟩ := h_not_hyp_146 X Z G C π mvpoly_poly_submodule_exists_lem_6 hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := h_sum_mem_hyp_18 (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma cont_sum_mem_lem (h_not_hyp_146 : MvpolyPolyConvexStruct) {C : MatrixLinearNs626 X 1} {π : Z → X} (mvpoly_poly_submodule_exists_lem_6 : C.IsMvpolyPolyAbsNeZeroPred2)
    (hpr : MatrixLinearNs54 G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ InjMvpolyPolyStruct C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := sum_mem_lem_1730 h_not_hyp_146 mvpoly_poly_submodule_exists_lem_6 hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma supp_subset_of_mvpoly_poly_lem_16 {X : Type} (C : MatrixLinearNs626 X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ InjMvpolyPolyStruct C, ContinuousAt (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), L x) t)
    (ha : ∀ s : Space2 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.abs_le_lem_6 s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + matrixNormSumDef s)| ≤ c) :
    ↑a.support ⊆ InjMvpolyPolyStruct C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have h_step_hyp_41164 : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have h_step_hyp_41780 : ∀ t : ℂ, matrixNormSumDef (IsConvexMeasureExistsPred2 t) = ‖t‖ ^ 2 := fun t => by simp [matrixNormSumDef, IsConvexMeasureExistsPred2]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have h_eq_hyp_322 : ∀ t, t ≠ β → t ∉ E → t ∉ InjMvpolyPolyStruct C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t h_step_hyp_60990 h_mem_hyp_104 matrix_linear_mem_lem_1702
    have h1 : MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ ≠ 0 := matrix_linear_mem_lem_1702
    have h2 : (IsConvexMeasureExistsPred2 t) 0 ∉ a.support := by
      intro h
      exact h_mem_hyp_104 (Finset.mem_erase.2 ⟨h_step_hyp_60990, h⟩)
    have := ha (IsConvexMeasureExistsPred2 t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(IsConvexMeasureExistsPred2 t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, h_step_hyp_41780] at this
    convert this using 2
    simp only [hf]
    ring
  have h_eventually_hyp_10 : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have h_eq_hyp_6872 : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have h_step_hyp_9710 : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds h_step_hyp_9710)
  have h_norm_eventually_hyp_6 : ∀ᶠ t in 𝓝[≠] β, t ∉ InjMvpolyPolyStruct C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (IsConvexMeasureExistsPred2 t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have h_eventually_hyp_168 : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [h_eventually_hyp_168] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have h_eventually_hyp_198 : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (h_eventually_hyp_10.and (h_eq_hyp_6872.and (h_norm_eventually_hyp_6.and (h_eventually_hyp_168.and h_eventually_hyp_198)))).exists
  have hk := h_eq_hyp_322 t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 h_step_hyp_41164
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma log_exists_lem_34 {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : MatrixLinearNs626 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : IsMatrixLinearExistsPred468 G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (matrix_linear_eq_lem_60 π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.sum_le_lem_116
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have mvpoly_poly_coeff_eq_lem_106 : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [mvpoly_poly_coeff_eq_lem_106]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : matrix_linear_eq_lem_60 π s x ≤ C₀ * Real.exp (L x) := polynomial_rings_eq_of_mvpoly_poly_lem_560.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, log_height_finrank_log_le_lem_8⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < matrix_linear_eq_lem_60 π s x :=
    lt_of_lt_of_le (by positivity) (polynomial_rings_eq_of_mvpoly_poly_lem_560.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (matrix_linear_eq_lem_60 π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem polynomial_rings_eq_lem_1672 : IsCoreArithmeticEqPred2206 := by
  intro _ h_not_hyp_146 hgauge hconn htrace h_step_hyp_52800 h_step_hyp_42736 X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd IsPolyCoeffNatDegLePred6 h_mem_hyp_1056
    h_step_hyp_53306
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, h_deriv_sum_hyp_4⟩ :=
    htrace X Z G T C π c (fun x => Real.log (matrix_linear_eq_lem_60 π s x)) μ a u hd.MatrixLinearNs2798 hd.principal ha
  obtain ⟨-, hfin, -⟩ := h_not_hyp_146 X Z G C π hd.MatrixLinearNs2798 hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (InjMvpolyPolyStruct C)ᶜ := by simp [hS]
  have h_mem_hyp_3954 : ∀ t, t ∈ S ↔ t ∈ InjMvpolyPolyStruct C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := IsPolyCoeffNatDegLePred6
  have hsupp := supp_subset_of_mvpoly_poly_lem_16 C L δ c₀ b
    (fun t ht => cont_sum_mem_lem h_not_hyp_146 hd.MatrixLinearNs2798 hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := log_exists_lem_34 hd
  have h_log_norm_eventually_hyp : IsLogNormSumExistsPred S (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), Real.log (matrix_linear_eq_lem_60 π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.deg_ne_lem * K, fun t ht => ?_⟩
    · rw [(h_deriv_sum_hyp_4 t ((h_mem_hyp_3954 t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have matrix_linear_mem_lem_1702 : t ∉ InjMvpolyPolyStruct C := (h_mem_hyp_3954 t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := sum_mem_lem_1730 h_not_hyp_146 hd.MatrixLinearNs2798 hd.principal matrix_linear_mem_lem_1702
      have h_mem_hyp_2992 := mem_of_mem_nhds hO
      have h1 := hb (IsConvexMeasureExistsPred2 t) matrix_linear_mem_lem_1702 fun h => matrix_linear_mem_lem_1702 (hsupp h)
      have h_step_hyp_41780 : matrixNormSumDef (IsConvexMeasureExistsPred2 t) = ‖t‖ ^ 2 := by simp [matrixNormSumDef, IsConvexMeasureExistsPred2]
      have hbs : (b.sum fun β r => r * Real.log (‖(IsConvexMeasureExistsPred2 t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (h_mem_hyp_3954 x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, h_step_hyp_41780] at h1
      have h2 : ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), Real.log (matrix_linear_eq_lem_60 π s x) ≤ ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), L x + C.deg_ne_lem * K := by
        rw [hsum t h_mem_hyp_2992, hsum t h_mem_hyp_2992]
        calc ∑ i, Real.log (matrix_linear_eq_lem_60 π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t h_mem_hyp_2992).1
          _ = ∑ i, L (π (τ i t)) + C.deg_ne_lem * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have h_mem_hyp_162 : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((h_mem_hyp_3954 b').2 ((h_mem_hyp_1056.2.2.1 i).2.1 b' hi))
  have key := h_step_hyp_52800 S (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), Real.log (matrix_linear_eq_lem_60 π s x))
    (fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t), a x) (fun b' => ∑ i with β i = b', m i) δ C.deg_ne_lem h_log_norm_eventually_hyp (hSc ▸ hA)
    (fun t ht => by rw [(h_deriv_sum_hyp_4 t ((h_mem_hyp_3954 t).not.1 ht)).1]; exact (h_deriv_sum_hyp_4 t ((h_mem_hyp_3954 t).not.1 ht)).2) fun b' hb' =>
      h_step_hyp_42736 X Z G T C π c _ μ a u k β e σ r₀ m b' hd.MatrixLinearNs2798 hd.principal ha h_mem_hyp_1056 h_step_hyp_53306 fun c' hc' => by
        subst hc'
        exact (h_mem_hyp_3954 c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => h_mem_hyp_162 i] at key

end Arithmetic2.MilnorWood.WittSubspaceNs138
