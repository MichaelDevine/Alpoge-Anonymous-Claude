import Proofs.Measure.MeasureMvpolyComplex12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section h_step_4845
variable {X ι : Type*} [Fintype ι] {τ : ι → X} {F : Set X}

theorem sum_eq_lem_547 {M : Type*} [AddCommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∑ᶠ x ∈ F, g x = ∑ i, g (τ i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem prod_eq_lem_154 {M : Type*} [CommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem sum_eq_of_ennreal_nnreal_lem_8 (h : BijOn τ univ F) (g : X → ℝ≥0∞) : ∑' x : F, g x = ∑ i, g (τ i) := by
  rw [← h.image_eq, tsum_image g h.injOn, tsum_univ (fun i => g (τ i)), tsum_fintype]

end h_step_4845

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem eq_of_mvpoly_eval_lem_2 (hU : U.mvpolyEvalDef_9) {ξ : AuxStruct22 n} (h : MvPolynomial.eval ξ U.Δ = 0) : U.aux_sym_124 ξ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 ?_
  rw [show U.p x = ξ from hx.2, h]

theorem mvpoly_dist_ne_zero_lem_2 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {ξ : AuxStruct22 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.aux_sym_377 → AuxStruct22 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.auxDef_2664 (ball ξ r) (σ i)) ∧ ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.aux_sym_124 ζ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ) ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem eq_of_convex_mvpoly_lem_2 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.auxDef_2664 O σ ∧ σ (U.p x) = x := by
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 O hO hc hΔ
  obtain ⟨i, -, hi⟩ := (h2 _ hp).surjOn (show x ∈ U.aux_sym_124 (U.p x) from ⟨hx, rfl⟩)
  exact ⟨σ i, h1 i, hi⟩

theorem dist_eq_lem_52 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {x : X} (hx : x ∈ U.Ω) :
    ∃ r > (0 : ℝ), ∃ σ, U.auxDef_2664 (ball (U.p x) r) σ ∧ σ (U.p x) = x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (mvpoly_eval_ne_zero_of_complex_lem_9 U.Δ) _ (hU.2.1 x hx)
  exact ⟨r, hr, eq_of_convex_mvpoly_lem_2 sh hU isOpen_ball (convex_ball _ r) hs hx (mem_ball_self hr)⟩

theorem nhds_lem_4 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {O O' : Set (AuxStruct22 n)} {σ σ' : AuxStruct22 n → X}
    (h : U.auxDef_2664 O σ) (h' : U.auxDef_2664 O' σ') {ξ : AuxStruct22 n} (hξ : ξ ∈ O) (h_step_26704 : ξ ∈ O') (e : σ ξ = σ' ξ) :
    σ =ᶠ[𝓝 ξ] σ' := by
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  rw [e] at h1
  filter_upwards [(tendsto_nhds_lem_72 h' h_step_26704).eventually h1, h'.1.mem_nhds h_step_26704] with ζ h2 h3
  rwa [(h'.2.2 ζ h3).2] at h2

theorem aux_lem_12070 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} {σ σ' : AuxStruct22 n → X} (h : U.auxDef_2664 O σ)
    (h' : U.auxDef_2664 O σ') (hO : IsPreconnected O) {ξ : AuxStruct22 n} (hξ : ξ ∈ O) (e : σ ξ = σ' ξ) : EqOn σ σ' O := by
  have key : O ⊆ {ζ | σ =ᶠ[𝓝 ζ] σ'} := by
    refine hO.subset_left_of_subset_union (v := {ζ | ∀ᶠ η in 𝓝 ζ, σ η ≠ σ' η})
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds ?_ ?_
      ⟨ξ, hξ, nhds_lem_4 sh hU h h' hξ hξ e⟩
    · exact Set.disjoint_left.2 fun ζ h1 h2 => h2.self_of_nhds (Filter.EventuallyEq.eq_of_nhds h1)
    · intro ζ hζ
      by_cases hc : σ ζ = σ' ζ
      · exact Or.inl (nhds_lem_4 sh hU h h' hζ hζ hc)
      · right
        have hΔ : MvPolynomial.eval ζ U.Δ ≠ 0 := by
          have := hU.2.1 _ (h.2.2 ζ hζ).1
          rwa [(h.2.2 ζ hζ).2] at this
        obtain ⟨r, hr, τ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hΔ
        have hm := mem_ball_self (x := ζ) hr
        obtain ⟨i, -, hi⟩ := (h2 ζ hm).surjOn (show σ ζ ∈ U.aux_sym_124 ζ from h.2.2 ζ hζ)
        obtain ⟨j, -, hj⟩ := (h2 ζ hm).surjOn (show σ' ζ ∈ U.aux_sym_124 ζ from h'.2.2 ζ hζ)
        have hij : i ≠ j := fun hij => hc (by rw [← hi, ← hj, hij])
        filter_upwards [nhds_lem_4 sh hU (h1 i) h hm hζ hi, nhds_lem_4 sh hU (h1 j) h' hm hζ hj,
          ball_mem_nhds ζ hr] with η e1 e2 aux_sym_7858 aux_sym_755
        exact hij ((h2 η aux_sym_7858).injOn (mem_univ i) (mem_univ j) (e1.trans (aux_sym_755.trans e2.symm)))
  exact fun ζ hζ => Filter.EventuallyEq.eq_of_nhds (key hζ)

theorem nhds_eq_lem_4 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ)
    {ξ : AuxStruct22 n} (hξ : ξ ∈ O) : map σ (𝓝 ξ) = 𝓝[U.Ω] (σ ξ) := by
  refine le_antisymm (tendsto_nhds_lem_72 h hξ) ?_
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  have h2 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    have := (sh n X U hU).1 _ (h.2.2 ξ hξ).1
    rwa [ContinuousWithinAt, (h.2.2 ξ hξ).2] at this
  intro s hs
  filter_upwards [h1, h2 hs] with x e1 e2
  rwa [mem_preimage, mem_preimage, e1] at e2

theorem mvpoly_continuous_ne_zero_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun ξ => ∑ᶠ x ∈ U.aux_sym_124 ξ, φ x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
  have hm := mem_ball_self (x := ξ) hr
  have : ContinuousAt (fun ζ => ∑ i, φ (σ i ζ)) ξ :=
    tendsto_finsetSum _ fun i _ => (hφ _ ((h1 i).2.2 ξ hm).1).tendsto.comp (tendsto_nhds_lem_72 (h1 i) hm)
  refine (this.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using (sum_eq_lem_547 (h2 ζ hζ) φ).symm

theorem mvpoly_complex_ne_zero_lem_40 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.aux_sym_124 ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using prod_eq_lem_154 (h2 ζ hζ) f

theorem mvpoly_complex_ne_zero_of_norm_lem (sh : mvpolyComplexDerivDef_4) (li : Liouville) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f)
    {m : ℕ} {C : ℝ} (h : ∀ x ∈ U.Ω, ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ m) : ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∏ᶠ x ∈ U.aux_sym_124 ξ, f x = MvPolynomial.eval ξ Q := by
  obtain ⟨Q, -, hQ⟩ := li n (2 * m * U.aux_sym_377) U.Δ _ ((C ^ 2) ^ U.aux_sym_377) hU.1 (mvpoly_complex_ne_zero_lem_40 sh hU hf) (by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
    have hm := mem_ball_self (x := ξ) hr
    rw [prod_eq_lem_154 (h2 ξ hm) f, norm_prod, ← Finset.prod_pow, pow_mul, ← mul_pow]
    calc ∏ i, ‖f (σ i ξ)‖ ^ 2 ≤ ∏ _i : Fin U.aux_sym_377, C ^ 2 * (1 + aux_sym_1914 ξ) ^ (2 * m) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h3 := h _ ((h1 i).2.2 ξ hm).1
          rw [((h1 i).2.2 ξ hm).2] at h3
          rw [mul_comm 2 m, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by simp)
  exact ⟨Q, hQ⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
