import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2 matrixNormSumDef)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma schemes_curves_prop_of_matrix_lem_10 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma mvpoly_poly_exists_lem_254 {U : MatrixLinearNs626 X n} {f g : X → ℂ} (hf : U.ComplexAnalyticNs154 f) (h : EqOn f g U.Ω) : U.ComplexAnalyticNs154 g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma mvpoly_poly_exists_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {g : X → ℂ}
    (hg : U.ComplexAnalyticNs154 g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (h_ne_zero_hyp_1138 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, h_eq_hyp_5250, h_step_hyp_32424, hdiff⟩ := ((witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, h_eq_hyp_702⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨h_eq_hyp_5250, by simpa [h_step_hyp_32424] using h_ne_zero_hyp_1138⟩
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨h_mem_hyp_2202, h_step_hyp_48168⟩ := h_eq_hyp_702 hξ
  have h_eq_hyp_7724 := hσ.2.2 ξ h_mem_hyp_2202
  simpa [h_eq_hyp_7724.2] using coeff_ne_zero_of_val_lem (σ ξ) h_eq_hyp_7724.1 h_step_hyp_48168

private lemma sum_le_of_cont_lem {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have h_mem_hyp_502 : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have h_step_hyp_20156 : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have h_inj_hyp_76 : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have h_le_hyp_14420 : π z ∈ W := hz ▸ hxW
    have h_mem_hyp_2450 : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, h_le_hyp_14420, h_mem_hyp_2450, ↓reduceDIte] at he
    have h2 : (H ⟨z, h_le_hyp_14420⟩).2 = (H ⟨z', h_mem_hyp_2450⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, h_le_hyp_14420⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', h_mem_hyp_2450⟩).2))
      simpa using this
    have h1 : (H ⟨z, h_le_hyp_14420⟩).1 = (H ⟨z', h_mem_hyp_2450⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have h_cont_mem_hyp_10 : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have h_le_hyp_14420 : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((h_cont_mem_hyp_10 z h_le_hyp_14420).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [h_mem_hyp_502 y hy.1 z h_le_hyp_14420]
    exact hy.2
  have polynomial_rings_eq_lem_148 : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) polynomial_rings_eq_lem_148
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => h_inj_hyp_76 y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact h_mem_hyp_502 y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := h_step_hyp_20156 z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_le_lem_1186 (ξ : Space2 n) : ‖ξ‖ ^ 2 ≤ matrixNormSumDef ξ := by
  have h : ‖ξ‖ ≤ √(matrixNormSumDef ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(matrixNormSumDef ξ) ^ 2 := by gcongr
    _ = matrixNormSumDef ξ := Real.sq_sqrt (polynomial_rings_le_lem_1180 ξ)

private lemma norm_le_lem_452 (ξ h_poly_hyp_58 : Space2 n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - h_poly_hyp_58‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + matrixNormSumDef h_poly_hyp_58) / r ^ 2) * (1 + matrixNormSumDef ξ) := by
  have h1 := norm_le_lem_1186 ξ
  have h2 := norm_le_lem_1186 h_poly_hyp_58
  have hn := polynomial_rings_le_lem_1180 ξ
  have hn₀ := polynomial_rings_le_lem_1180 h_poly_hyp_58
  have ht : ‖ξ - h_poly_hyp_58‖ ^ 2 ≤ 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef h_poly_hyp_58 := by
    have := norm_sub_le ξ h_poly_hyp_58
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖h_poly_hyp_58‖)]
  have hm : max 1 (‖ξ - h_poly_hyp_58‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - h_poly_hyp_58‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - h_poly_hyp_58‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * matrixNormSumDef ξ + 2 * matrixNormSumDef h_poly_hyp_58 ≤ 2 * (1 + matrixNormSumDef h_poly_hyp_58) * (1 + matrixNormSumDef ξ) := by nlinarith
  have h4 : (2 * matrixNormSumDef ξ + 2 * matrixNormSumDef h_poly_hyp_58) / r ^ 2 ≤ 2 * (1 + matrixNormSumDef h_poly_hyp_58) * (1 + matrixNormSumDef ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - h_poly_hyp_58‖ ^ 2 / r ^ 2 ≤ (2 * matrixNormSumDef ξ + 2 * matrixNormSumDef h_poly_hyp_58) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - h_poly_hyp_58‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + matrixNormSumDef h_poly_hyp_58) * (1 + matrixNormSumDef ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma polynomial_rings_finite_lem_20 {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.AbelianHeightsNs8 π e) (ξ : Space2 n) : ((U.pull π).abs_le_lem_6 ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma norm_exists_lem_2 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U V : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hV : V.IsMvpolyPolyAbsNeZeroPred2)
    (h_nonempty_hyp_18 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.ComplexAnalyticNs154 (k i)) :
    ∃ (K : Set (Space2 n)) (C : ℝ), IsMvpolyPolyCompactNeZeroPred U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.AbelianHeightsNs8 π e → V.AbelianHeightsNs8 π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).ComplexAnalyticNs154 f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * cont_measurable_norm_eq_lem k (π z) ≤ c * (1 + matrixNormSumDef (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).abs_le_lem_6 ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * cont_measurable_norm_eq_lem k x ≤ C * b * (1 + matrixNormSumDef (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h_nonempty_hyp_18
  set h_poly_hyp_58 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball h_poly_hyp_58 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) h_poly_hyp_58 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with h_step_hyp_7974
  have hr : 0 < r := by positivity
  have hrε : closedBall h_poly_hyp_58 r ⊆ ball h_poly_hyp_58 ε := closedBall_subset_ball (by rw [h_step_hyp_7974]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X V hV).2.2.1 (ball h_poly_hyp_58 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU).1
  have h_cont_hyp_10 : ∀ i, ContinuousOn (fun ξ => MilnorWood.cont_measurable_norm_eq_lem k (σ i ξ)) (ball h_poly_hyp_58 ε) := fun i => by
    simp only [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall h_poly_hyp_58 r).exists_bound_of_continuousOn ((h_cont_hyp_10 i).mono hrε)
  set CoreArithmeticNs1920 := ∑ i, |M i|
  have h_step_hyp_15548 : ∀ i, ∀ ξ ∈ closedBall h_poly_hyp_58 r, MilnorWood.cont_measurable_norm_eq_lem k (σ i ξ) ≤ CoreArithmeticNs1920 := fun i ξ hξ =>
    calc _ ≤ ‖MilnorWood.cont_measurable_norm_eq_lem k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ CoreArithmeticNs1920 := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h_le_hyp_15002 : 0 ≤ CoreArithmeticNs1920 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall h_poly_hyp_58 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall h_poly_hyp_58 r
  set C₁ := 1 + 2 * (1 + matrixNormSumDef h_poly_hyp_58) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := polynomial_rings_le_lem_1180 h_poly_hyp_58; positivity
  refine ⟨K, V.deg_ne_lem * CoreArithmeticNs1920 * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU h_mem_hyp_452 hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X X' V π e hV h_mem_hyp_452
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have h_mem_hyp_1148 : ∀ z, π z ∈ V.Ω → MilnorWood.cont_measurable_norm_eq_lem g z = ‖f z‖ ^ 2 * MilnorWood.cont_measurable_norm_eq_lem k (π z) := by
    intro z hz
    simp only [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have h_le_hyp_13648 : ∀ z, 0 ≤ MilnorWood.cont_measurable_norm_eq_lem g z := fun z => polynomial_rings_le_lem_1180 _
  have hg : ∀ i, g i ∈ (V.pull π).core_arithmetic_eq_lem_244 (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨mvpoly_poly_exists_lem_254 (schemes_curves_prop_of_matrix_lem_10 hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ MilnorWood.cont_measurable_norm_eq_lem g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have matrix_linear_eq_lem_5150 : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + matrixNormSumDef (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, MatrixLinearNs626.α, MatrixLinearNs626.pull, Function.comp]
        exact Real.exp_log (by have := polynomial_rings_le_lem_1180 (V.p (π z)); positivity)
      rw [matrix_linear_eq_lem_5150]
      have := polynomial_rings_le_lem_1180 (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ MilnorWood.cont_measurable_norm_eq_lem g z := h1
        _ = ‖f z‖ ^ 2 * MilnorWood.cont_measurable_norm_eq_lem k (π z) := h_mem_hyp_1148 z hz'
        _ ≤ c * (1 + matrixNormSumDef (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + matrixNormSumDef (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := witt_subspace_eq_of_mvpoly_poly_lem_350.bernstein n X' (V.pull π) ι g 1 h_poly_hyp_58 r (V.deg_ne_lem * CoreArithmeticNs1920 * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have h_step_hyp_26934 : (V.pull π).abs_le_lem_6 ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [MatrixLinearNs626.abs_le_lem_6, MatrixLinearNs626.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, h_step_hyp_38032⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.abs_le_lem_6 ξ from ⟨hz, h_step_hyp_38032⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (h_mem_hyp_452.2 _ (hmem i ξ hξ))
    rw [h_step_hyp_26934, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, MilnorWood.cont_measurable_norm_eq_lem g z ≤ ∑ _i : Fin V.deg_ne_lem, CoreArithmeticNs1920 * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := polynomial_rings_finite_lem_20 hU hcU (U.p (σ i ξ))
          have h_eq_hyp_2782 := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at h_eq_hyp_2782
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, MilnorWood.cont_measurable_norm_eq_lem g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * MilnorWood.cont_measurable_norm_eq_lem k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [h_mem_hyp_1148 z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) h_eq_hyp_2782
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm CoreArithmeticNs1920 b]
          exact mul_le_mul hle (h_step_hyp_15548 i ξ hξ) (polynomial_rings_le_lem_1180 _) hb
      _ = V.deg_ne_lem * CoreArithmeticNs1920 * b := by simp [Finset.sum_const, mul_assoc])
  have h_eq_hyp_8842 := polynomial_rings_finite_lem_20 hV h_mem_hyp_452 (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ h_eq_hyp_8842] at hx'
  have hA' : ∑ z ∈ A, MilnorWood.cont_measurable_norm_eq_lem g z ≤ ∑ z ∈ h_eq_hyp_8842.toFinset, MilnorWood.cont_measurable_norm_eq_lem g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => h_eq_hyp_8842.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [MatrixLinearNs626.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => h_le_hyp_13648 z
  have h_sum_mem_hyp_72 : ∑ z ∈ A, MilnorWood.cont_measurable_norm_eq_lem g z = (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood.cont_measurable_norm_eq_lem k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [h_mem_hyp_1148 z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.deg_ne_lem : ℝ) * CoreArithmeticNs1920 * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood.cont_measurable_norm_eq_lem k x = ∑ z ∈ A, MilnorWood.cont_measurable_norm_eq_lem g z := h_sum_mem_hyp_72.symm
    _ ≤ V.deg_ne_lem * CoreArithmeticNs1920 * b * max 1 (‖V.p x - h_poly_hyp_58‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.deg_ne_lem * CoreArithmeticNs1920 * b * (C₁ * (1 + matrixNormSumDef (V.p x))) := by gcongr; exact norm_le_lem_452 _ _ hr
    _ = V.deg_ne_lem * CoreArithmeticNs1920 * C₁ * b * (1 + matrixNormSumDef (V.p x)) := by ring

private def IsWittSubspaceExistsPred242 (ξ : Space2 n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma polynomial_rings_eq_lem_5808 (ξ : Space2 n) : matrixNormSumDef (IsWittSubspaceExistsPred242 ξ) = 1 + matrixNormSumDef ξ := by
  simp [matrixNormSumDef, IsWittSubspaceExistsPred242, Fintype.sum_option]

private lemma polynomial_rings_eq_lem_3958 {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    matrixNormSumDef (fun q : ι × κ => u q.1 * v q.2) = matrixNormSumDef u * matrixNormSumDef v := by
  rw [matrixNormSumDef, matrixNormSumDef, matrixNormSumDef, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma norm_eq_lem_212 {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    matrixNormSumDef (fun i => u i * c) = matrixNormSumDef u * ‖c‖ ^ 2 := by
  simp [matrixNormSumDef, mul_pow, Finset.sum_mul]

theorem polynomial_rings_eq_lem_5304 : IsCoreArithmeticEqPred450 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n X _ U L hU hL
  obtain ⟨B, B', ⟨submoduleDef_132, CoreArithmeticNs2938, h_step_hyp_45492, hA⟩, ⟨polynomialRingsDef_984, CoreArithmeticNs3368, h_step_hyp_11080, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have absDef_164 := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  have h_eq_hyp_3438 := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, CoreArithmeticNs2938 k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, h0] at this
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ l : Option (Fin n), U.MatrixLinearNs1264 fun x => IsWittSubspaceExistsPred242 (U.p x) l := by
    intro l
    refine absDef_164.2.2.1 _ _ (absDef_164.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [IsWittSubspaceExistsPred242]
  set W : Fin submoduleDef_132 × Option (Fin n) → X → ℂ := fun q x => CoreArithmeticNs2938 q.1 x * IsWittSubspaceExistsPred242 (U.p x) q.2 with h_eq_hyp_5796
  have h_step_hyp_14784 : ∀ q, U.MatrixLinearNs1264 (W q) := fun q => (absDef_164.2.1 _ _ (h_step_hyp_45492 q.1) (matrix_linear_eq_of_mvpoly_poly_lem_444 q.2)).2
  have h_step_hyp_25826 : ∀ x, MilnorWood.cont_measurable_norm_eq_lem W x = MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x * (1 + matrixNormSumDef (U.p x)) := fun x => by
    simp only [MilnorWood.cont_measurable_norm_eq_lem, W]
    rw [polynomial_rings_eq_lem_3958 (fun k => CoreArithmeticNs2938 k x) (IsWittSubspaceExistsPred242 (U.p x)), polynomial_rings_eq_lem_5808]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := mvpoly_poly_exists_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350 hU.1 (h_step_hyp_45492 k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, IsWittSubspaceExistsPred242] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, IsWittSubspaceExistsPred242, hgx]
  obtain ⟨V, J, h, MatrixLinearNs826, hV, h_step_hyp_9368, h_ne_zero_hyp_820⟩ :=
    witt_subspace_eq_of_mvpoly_poly_lem_350.mvpoly_poly_exists_lem_94 n X U (Fin submoduleDef_132 × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU h_step_hyp_14784 hind
  obtain ⟨h_step_hyp_12520, h_nonempty_hyp_18, ⟨h', h_step_hyp_20230, h_step_hyp_53082, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [h_step_hyp_53082]; exact fun x hx => hx.1
  set k : Fin polynomialRingsDef_984 × Option (Fin n) → X → ℂ := fun q x => CoreArithmeticNs3368 q.1 x * IsWittSubspaceExistsPred242 (U.p x) q.2 * (h x)⁻¹ with h_step_hyp_5224
  have hk : ∀ q, V.ComplexAnalyticNs154 (k q) := fun q => by
    have h_eq_hyp_1534 := witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 n X V h_step_hyp_12520
    have hinv : V.MatrixLinearNs1264 h⁻¹ := h_eq_hyp_1534.2.2.2.2.1 h (hUV h h_step_hyp_9368) fun x hx => (h_ne_zero_hyp_820 x hx).1
    exact ((h_eq_hyp_1534.2.1 _ _ (h_eq_hyp_1534.2.1 _ _ (hUV _ (h_step_hyp_11080 q.1)) (hUV _ (matrix_linear_eq_of_mvpoly_poly_lem_444 q.2))).2 hinv).2).1
  have h_cont_hyp_10 : ∀ x, MilnorWood.cont_measurable_norm_eq_lem k x = MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 x * (1 + matrixNormSumDef (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [MilnorWood.cont_measurable_norm_eq_lem, k]
    rw [norm_eq_lem_212 (fun q : Fin polynomialRingsDef_984 × Option (Fin n) => CoreArithmeticNs3368 q.1 x * IsWittSubspaceExistsPred242 (U.p x) q.2) (h x)⁻¹,
      polynomial_rings_eq_lem_3958 (fun j => CoreArithmeticNs3368 j x) (IsWittSubspaceExistsPred242 (U.p x)), polynomial_rings_eq_lem_5808, norm_inv, inv_pow]
  have matrix_linear_eq_lem_5150 : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x / MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, val_fld_5594, hbound⟩ := norm_exists_lem_2 witt_subspace_eq_of_mvpoly_poly_lem_350 hU.1 h_step_hyp_12520 h_nonempty_hyp_18 hVU hk
  refine ⟨K, C * max MatrixLinearNs826 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf h_le_hyp_9416
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * MilnorWood.cont_measurable_norm_eq_lem k (π z) ≤ c' * (1 + matrixNormSumDef (V.p (π z))) := by
    refine ⟨max c 0 * MatrixLinearNs826, fun z hz => ?_⟩
    have h_mem_hyp_1992 := hVU hz
    obtain ⟨infPlaceFinPlaceDiscrDef, mvpoly_poly_ideal_exists_lem_42, -⟩ := h_ne_zero_hyp_820 (π z) hz
    have h_ne_zero_hyp_1368 := (hA _ h_mem_hyp_1992).1
    have hB0 := (hB _ h_mem_hyp_1992).1
    have hP : 0 < 1 + matrixNormSumDef (U.p (π z)) := by linarith [polynomial_rings_le_lem_1180 (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 infPlaceFinPlaceDiscrDef) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 (π z) / MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 (π z)) := by
      have := hc z h_mem_hyp_1992
      rw [Function.comp_apply, matrix_linear_eq_lem_5150 _ h_mem_hyp_1992] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h_cont_hyp_10, h_step_hyp_25826] at *
    calc ‖f z‖ ^ 2 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 (π z) * (1 + matrixNormSumDef (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 (π z) / MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 (π z)) *
          (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 (π z) * (1 + matrixNormSumDef (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 (π z) * (1 + matrixNormSumDef (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (MatrixLinearNs826 * (‖h (π z)‖ ^ 2 * (1 + matrixNormSumDef (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * MatrixLinearNs826 * (1 + matrixNormSumDef (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd h_le_hyp_9416
  have analyticMatrixDef := (witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X X' U π e hU.1 hcov).1
  have h_step_hyp_3236 : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.MatrixLinearNs1264 (Y i)) →
      ContinuousOn (MilnorWood.cont_measurable_norm_eq_lem Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((h_eq_hyp_3438.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have h_cont_hyp_166 : ContinuousOn (B - B') U.Ω :=
    (((h_step_hyp_3236 CoreArithmeticNs2938 h_step_hyp_45492).log fun x hx => (hA x hx).1.ne').sub ((h_step_hyp_3236 CoreArithmeticNs3368 h_step_hyp_11080).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := h_nonempty_hyp_18
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := h_step_hyp_53082 ▸ hy
  have h_cont_eq_hyp : U.Ω ⊆ closure V.Ω := by
    rw [h_step_hyp_53082]; exact (h_eq_hyp_3438.2.2.2.2.2.2.1 hU.2.isPreconnected h' h_step_hyp_20230.1 ⟨y, hy'.1, hy'.2⟩).1
  refine sum_le_of_cont_lem hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X' (U.pull π) analyticMatrixDef).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (h_cont_hyp_166.rexp)) hVU h_cont_eq_hyp fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨infPlaceFinPlaceDiscrDef, -, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := h_ne_zero_hyp_820 x hx
  have hs := hV' x hx A hA'
  have h_ne_zero_hyp_1368 := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + matrixNormSumDef (U.p x) := by linarith [polynomial_rings_le_lem_1180 (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 infPlaceFinPlaceDiscrDef) 2
  rw [h_cont_hyp_10] at hs
  rw [h_step_hyp_25826] at polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [matrix_linear_eq_lem_5150 x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have h_step_hyp_9860 : 0 ≤ C * b := mul_nonneg val_fld_5594 hb
  have h1 : s * MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 x * (1 + matrixNormSumDef (U.p x)) ≤ C * b * ((1 + matrixNormSumDef (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 x * (1 + matrixNormSumDef (U.p x)) ≤
      C * max MatrixLinearNs826 0 * b * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x * (1 + matrixNormSumDef (U.p x))) := by
    refine h1.trans ?_
    have : (1 + matrixNormSumDef (V.p x)) * ‖h x‖ ^ 2 ≤ max MatrixLinearNs826 0 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x * (1 + matrixNormSumDef (U.p x))) := by
      rw [mul_comm]; exact polynomial_rings_le_of_mvpoly_poly_lem_152.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + matrixNormSumDef (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max MatrixLinearNs826 0 * (MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x * (1 + matrixNormSumDef (U.p x)))) :=
          mul_le_mul_of_nonneg_left this h_step_hyp_9860
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs3368 x * (1 + matrixNormSumDef (U.p x)) ≤
      C * max MatrixLinearNs826 0 * b * MilnorWood.cont_measurable_norm_eq_lem CoreArithmeticNs2938 x * (1 + matrixNormSumDef (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end Arithmetic2.MilnorWood.Order
