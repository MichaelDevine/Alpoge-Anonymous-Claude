import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1002NormSumLe
import Proofs.PolynomialRings.PolynomialRingsNs1970DerivEqMvpoly
import Proofs.ComplexAnalytic.ComplexAnalyticNs24DiffDerivDeriv

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs2078

namespace Arithmetic2.Hyperbolic

variable {N n : ℕ}

private def combinatorics_graph_eq_of_finrank_lem (L : ℂ → Fin (n + 1) → Space2 N) (V : ℂ → Space2 N) (z : ℂ) : Space2 (n + 1) :=
  fun a => L z a ⬝ᵥ V z

private theorem convex_measure_prop_lem_162 {L : ℂ → Fin (n + 1) → Space2 N} {V : ℂ → Space2 N} {z : ℂ}
    (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z) : AnalyticAt ℂ (combinatorics_graph_eq_of_finrank_lem L V) z := by
  rw [analyticAt_pi_iff]
  intro a
  have h_le_hyp_5712 : AnalyticAt ℂ (fun w => L w a) z := analyticAt_pi_iff.1 hL a
  simp only [combinatorics_graph_eq_of_finrank_lem, dotProduct]
  have h := Finset.analyticAt_sum (f := fun i w => L w a i * V w i) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 h_le_hyp_5712 i).mul (analyticAt_pi_iff.1 hV i))
  convert h using 1
  ext w
  simp

private theorem has_deriv_deriv_eq_of_diff_lem_8 {L : ℂ → Fin (n + 1) → Space2 N} {V : ℂ → Space2 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    HasDerivAt (combinatorics_graph_eq_of_finrank_lem L V) (fun a => deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z) z := by
  rw [hasDerivAt_pi]
  intro a
  have h_le_hyp_5712 : HasDerivAt (fun w => L w a) (deriv L z a) z := hasDerivAt_pi.1 hL.hasDerivAt a
  have hV' := hV.hasDerivAt
  simp only [combinatorics_graph_eq_of_finrank_lem, dotProduct]
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun w => L w a i) (deriv L z a i) z := hasDerivAt_pi.1 h_le_hyp_5712 i
  have h2 : HasDerivAt (fun w => V w i) (deriv V z i) z := hasDerivAt_pi.1 hV' i
  convert h1.mul h2 using 1

private theorem deriv_norm_le_of_diff_lem_4 {L : ℂ → Fin (n + 1) → Space2 N} {V : ℂ → Space2 N} {z : ℂ}
    (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z) :
    ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖ ≤ N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by
  rw [(has_deriv_deriv_eq_of_diff_lem_8 hL hV).deriv]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  calc ‖deriv L z a ⬝ᵥ V z + L z a ⬝ᵥ deriv V z‖
      ≤ ‖deriv L z a ⬝ᵥ V z‖ + ‖L z a ⬝ᵥ deriv V z‖ := norm_add_le _ _
    _ ≤ N * ‖deriv L z a‖ * ‖V z‖ + N * ‖L z a‖ * ‖deriv V z‖ :=
        add_le_add (ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.norm_sum_le_lem_132 _ _)
          (ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.norm_sum_le_lem_132 _ _)
    _ ≤ N * ‖deriv L z‖ * ‖V z‖ + N * ‖L z‖ * ‖deriv V z‖ := by
        gcongr
        · exact norm_le_pi_norm (deriv L z) a
        · exact norm_le_pi_norm (L z) a
    _ = N * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) := by ring

private theorem convex_measure_eq_lem_236 {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N}
    {X V : ℂ → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} {s z : ℂ}
    (hX : AnalyticAt ℂ X z) (hL : AnalyticAt ℂ L z) (hV : AnalyticAt ℂ V z)
    (hE : AnalyticAt ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, L p.2, p.1 • combinatorics_graph_eq_of_finrank_lem L V p.2)) (s, z) := by
  have norm_le_lem_26 : AnalyticAt ℂ (fun p : ℂ × ℂ => combinatorics_graph_eq_of_finrank_lem L V p.2) (s, z) :=
    AnalyticAt.comp (g := combinatorics_graph_eq_of_finrank_lem L V) (f := fun p : ℂ × ℂ => p.2) (convex_measure_prop_lem_162 hL hV) analyticAt_snd
  have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := hX.comp analyticAt_snd
  have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ => L p.2) (s, z) := hL.comp analyticAt_snd
  have hg : AnalyticAt ℂ (fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • combinatorics_graph_eq_of_finrank_lem L V p.2)) (s, z) :=
    hX2.prod (hL2.prod (analyticAt_fst.smul norm_le_lem_26))
  exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, L p.2, p.1 • combinatorics_graph_eq_of_finrank_lem L V p.2)) hE hg

private theorem deriv_norm_le_of_diff_lem_6 {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N}
    {X V : ℂ → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N} {s z : ℂ}
    (hX : DifferentiableAt ℂ X z) (hL : DifferentiableAt ℂ L z) (hV : DifferentiableAt ℂ V z)
    (hE : DifferentiableAt ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)) :
    ‖deriv (fun w => E (X w, L w, s • combinatorics_graph_eq_of_finrank_lem L V w)) z‖ ≤
      ‖fderiv ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)‖ * (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖) := by
  have hc := has_deriv_deriv_eq_of_diff_lem_8 hL hV
  have hg : HasDerivAt (fun w => (X w, L w, s • combinatorics_graph_eq_of_finrank_lem L V w))
      (deriv X z, deriv L z, s • deriv (combinatorics_graph_eq_of_finrank_lem L V) z) z :=
    hX.hasDerivAt.prodMk (hL.hasDerivAt.prodMk (hc.differentiableAt.hasDerivAt.const_smul s))
  have h := hE.hasFDerivAt.comp_hasDerivAt z hg
  rw [show deriv (fun w => E (X w, L w, s • combinatorics_graph_eq_of_finrank_lem L V w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  simp only [Prod.norm_def, norm_smul]
  refine max_le ?_ (max_le ?_ ?_)
  · have := norm_nonneg (deriv L z); have := norm_nonneg (deriv (combinatorics_graph_eq_of_finrank_lem L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv (combinatorics_graph_eq_of_finrank_lem L V) z); nlinarith [norm_nonneg s]
  · have := norm_nonneg (deriv X z); have := norm_nonneg (deriv L z); linarith


private theorem has_deriv_eq_lem_88 {k : ℕ} {f g : ℂ → Space2 k} {f' g' : Space2 k} {z : ℂ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) :
    HasDerivAt (fun w => f w ⬝ᵥ g w) (f' ⬝ᵥ g z + f z ⬝ᵥ g') z := by
  have hf' := hasDerivAt_pi.1 hf
  have hg' := hasDerivAt_pi.1 hg
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hf' i).mul (hg' i))
  simpa [dotProduct, Finset.sum_add_distrib] using this

private theorem convex_measure_prop_of_submodule_lem_2 (C : Cone N n) {y : Space2 N} {B L : Fin (n + 1) → Space2 N} {ρ : ℝ}
    {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N} {V : Space2 N}
    (h_mem_hyp_2074 : ∀ V, C.ConvexMeasureConeNs6 y V → V ∈ Submodule.span ℂ (Set.range B))
    (h_sum_hyp_218 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_step_hyp_4904 : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : Space2 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.matrix_linear_nonempty_lem_12 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (hV : C.ConvexMeasureConeNs6 y V) :
    deriv (fun s : ℂ => E (y, L, s • fun a => L a ⬝ᵥ V)) 0 = V := by
  have hd : DifferentiableAt ℂ E (y, L, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have h_step_hyp_45128 : HasDerivAt (fun s : ℂ => ((y, L, s • fun a => L a ⬝ᵥ V) :
      Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1)))
      ((0 : Space2 N), (0 : Fin (n + 1) → Space2 N), fun a => L a ⬝ᵥ V) 0 := by
    refine (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ?_)
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (fun a => L a ⬝ᵥ V)
  have hd' : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, (0 : ℂ) • fun a => L a ⬝ᵥ V) := by
    simpa using hd.hasFDerivAt
  have h := hd'.comp_hasDerivAt (0 : ℂ) h_step_hyp_45128
  refine h.deriv.trans ?_
  rw [ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.matrix_linear_prop_of_submodule_lem_92 C h_mem_hyp_2074 h_sum_hyp_218 hρ h_step_hyp_4904 hE]
  exact (ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.sum_eq_of_submodule_lem_4 h_sum_hyp_218 (h_mem_hyp_2074 V hV)).symm

private theorem convex_measure_prop_of_submodule_lem (C : Cone N n) {X V : ℂ → Space2 N} {L : ℂ → Fin (n + 1) → Space2 N}
    {B : Fin (n + 1) → Space2 N} {ρ : ℝ} {E : Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1) → Space2 N}
    (hX : AnalyticAt ℂ X 0) (hL : AnalyticAt ℂ L 0) (hV : AnalyticAt ℂ V 0) (hV0 : V 0 = 0)
    (htan : ∀ᶠ z in 𝓝 0, C.ConvexMeasureConeNs6 (X z) (V z)) (h_step_hyp_27468 : ∀ᶠ z in 𝓝 0, E (X z, L z, 0) = X z)
    (h_mem_hyp_2074 : ∀ V, C.ConvexMeasureConeNs6 (X 0) V → V ∈ Submodule.span ℂ (Set.range B))
    (h_sum_hyp_218 : ∀ a b, L 0 a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (h_step_hyp_4904 : E (X 0, L 0, 0) = X 0)
    (hE : ∀ v ∈ closedBall (0 : Space2 (n + 1)) ρ, AnalyticAt ℂ E (X 0, L 0, v) ∧ E (X 0, L 0, v) ∈ C.matrix_linear_nonempty_lem_12 ∧
      ∀ a, L 0 a ⬝ᵥ (E (X 0, L 0, v) - X 0) = v a) (t : ℂ) :
    deriv (fun z => E (X z, L z, t • combinatorics_graph_eq_of_finrank_lem L V z)) 0 = deriv X 0 + t • deriv V 0 := by
  have hd : DifferentiableAt ℂ E (X 0, L 0, 0) := (hE 0 (mem_closedBall_self hρ.le)).1.differentiableAt
  have hX' := hX.differentiableAt.hasDerivAt
  have hL' := hL.differentiableAt.hasDerivAt
  have hV' := hV.differentiableAt.hasDerivAt
  have hc : HasDerivAt (combinatorics_graph_eq_of_finrank_lem L V) (fun a => L 0 a ⬝ᵥ deriv V 0) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have h := has_deriv_eq_lem_88 (hasDerivAt_pi.1 hL' a) hV'
    simpa [combinatorics_graph_eq_of_finrank_lem, hV0] using h
  have hc0 : combinatorics_graph_eq_of_finrank_lem L V 0 = 0 := by funext a; simp [combinatorics_graph_eq_of_finrank_lem, hV0]
  have h1 : fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0) = deriv X 0 := by
    have hg : HasDerivAt (fun z => ((X z, L z, (0 : Space2 (n + 1))) :
        Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1))) (deriv X 0, deriv L 0, 0) 0 :=
      hX'.prodMk (hL'.prodMk (hasDerivAt_const _ _))
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg
    have h2 : HasDerivAt X (fderiv ℂ E (X 0, L 0, 0) (deriv X 0, deriv L 0, 0)) 0 :=
      h.congr_of_eventuallyEq (by filter_upwards [h_step_hyp_27468] with z hz; exact hz.symm)
    exact h2.unique hX'
  have h_step_hyp_63362 : C.ConvexMeasureConeNs6 (X 0) (deriv V 0) := by
    intro j
    have hgr : HasDerivAt (fun z => deriv_sum_eq_lem_42 (C.eqn j) (X z))
        (fun i => ∑ k, MvPolynomial.eval (X 0) (MvPolynomial.pderiv k (MvPolynomial.pderiv i (C.eqn j))) *
          deriv X 0 k) 0 :=
      hasDerivAt_pi.2 fun i => ConvexMeasureNs1032.ConvexMeasureNs2078.PolynomialRingsNs1970.has_deriv_eq_of_mvpoly_poly_lem_4 _ hX'
    have h := has_deriv_eq_lem_88 hgr hV'
    rw [hV0, dotProduct_zero, zero_add] at h
    have h0 : HasDerivAt (fun z => deriv_sum_eq_lem_42 (C.eqn j) (X z) ⬝ᵥ V z) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
        (by filter_upwards [htan] with z hz; exact hz j)
    exact h.unique h0
  have h3 : fderiv ℂ E (X 0, L 0, 0) (0, 0, fun a => L 0 a ⬝ᵥ deriv V 0) = deriv V 0 := by
    rw [ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.matrix_linear_prop_of_submodule_lem_92 C h_mem_hyp_2074 h_sum_hyp_218 hρ h_step_hyp_4904 hE]
    exact (ConvexMeasureNs1032.ConvexMeasureNs2078.MatrixLinearNs1002.sum_eq_of_submodule_lem_4 h_sum_hyp_218 (h_mem_hyp_2074 _ h_step_hyp_63362)).symm
  have hg : HasDerivAt (fun z => ((X z, L z, t • combinatorics_graph_eq_of_finrank_lem L V z) :
      Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1)))
      (deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) 0 :=
    hX'.prodMk (hL'.prodMk (hc.const_smul t))
  have h_exp_le_hyp_114 : HasFDerivAt E (fderiv ℂ E (X 0, L 0, 0)) (X 0, L 0, t • combinatorics_graph_eq_of_finrank_lem L V 0) := by
    rw [hc0, smul_zero]; exact hd.hasFDerivAt
  have h := h_exp_le_hyp_114.comp_hasDerivAt (0 : ℂ) hg
  refine h.deriv.trans ?_
  have hsplit : ((deriv X 0, deriv L 0, t • fun a => L 0 a ⬝ᵥ deriv V 0) :
      Space2 N × (Fin (n + 1) → Space2 N) × Space2 (n + 1)) =
      (deriv X 0, deriv L 0, 0) + t • ((0 : Space2 N), (0 : Fin (n + 1) → Space2 N),
        fun a => L 0 a ⬝ᵥ deriv V 0) := by
    simp
  rw [hsplit, map_add, map_smul, h1, h3]


private theorem norm_le_lem_504 {C : Cone N n} {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (h : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    C.IsFrame (X z) (Fin.cons (X z) (B z)) ∧ ‖X z‖ ≤ max T (N * T) ∧ 1 ≤ max T (N * T) * ‖X z‖ ∧
      ‖(Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N)‖ ≤ max T (N * T) ∧ ‖L z‖ ≤ max T (N * T) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N) b = if a = b then 1 else 0 := by
  obtain ⟨hfr, hX, hB, hL⟩ := h
  obtain ⟨hfz, h_norm_lt_hyp_44⟩ := hfr z hz
  have h_eq_hyp_8498 := hX.2.1 z hz
  have h_step_hyp_42790 := hB.2.1 z hz
  have h_step_hyp_58444 := hL.2.1 z hz
  have hT : 0 ≤ T := (norm_nonneg _).trans h_eq_hyp_8498
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using h_norm_lt_hyp_44 0 0
  have h2 : (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := by
    have := MatrixLinearNs1002.norm_sum_le_lem_132 (L z 0) (X z)
    rwa [h1, norm_one] at this
  have h3 : ‖L z 0‖ ≤ T := (norm_le_pi_norm (L z) 0).trans h_step_hyp_58444
  refine ⟨hfz, h_eq_hyp_8498.trans (le_max_left _ _), ?_, ?_, h_step_hyp_58444.trans (le_max_left _ _), h_norm_lt_hyp_44⟩
  · calc (1 : ℝ) ≤ N * ‖L z 0‖ * ‖X z‖ := h2
      _ ≤ N * T * ‖X z‖ := by gcongr
      _ ≤ max T (N * T) * ‖X z‖ := by gcongr; exact le_max_right _ _
  · refine (pi_norm_le_iff_of_nonneg (hT.trans (le_max_left _ _))).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h_eq_hyp_8498.trans (le_max_left _ _)
    · simpa using ((norm_le_pi_norm (B z) j).trans h_step_hyp_42790).trans (le_max_left _ _)

private theorem integrable_deriv_eq_of_analytic_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {f : ℂ → E} (hf : IsAnalyticDerivNormLePred T f) : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.1.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem integral_prop_of_deriv_norm_lem_2 {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    [CompleteSpace E₃] [NormedAddCommGroup E₄] [NormedSpace ℂ E₄] {f : ℂ → E₄} {X : ℂ → E₁} {L : ℂ → E₂} {V : ℂ → E₃}
    {T c : ℝ} (hX : IsAnalyticDerivNormLePred T X) (hL : IsAnalyticDerivNormLePred T L) (hV : IsAnalyticDerivNormLePred T V)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ c ^ 2 * (9 * T) := by
  have iX := integrable_deriv_eq_of_analytic_lem hX
  have iL := integrable_deriv_eq_of_analytic_lem hL
  have idealDef_208 := integrable_deriv_eq_of_analytic_lem hV
  have h_integrable_hyp_146 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2) (ball 0 1) := iX.add iL
  have hsum : IntegrableOn (fun z => c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)))
      (ball 0 1) := ((iX.add iL).add idealDef_208).const_mul 3 |>.const_mul (c ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, c ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2 + ‖deriv V z‖ ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have h := hf z hz
        have h0 : 0 ≤ ‖deriv f z‖ := norm_nonneg _
        have hx := norm_nonneg (deriv X z)
        have hl := norm_nonneg (deriv L z)
        have core_arithmetic_eq_lem_15176 := norm_nonneg (deriv V z)
        calc ‖deriv f z‖ ^ 2 ≤ (c * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ h0 h 2
          _ ≤ _ := by
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
            nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv L z‖), sq_nonneg (‖deriv X z‖ - ‖deriv V z‖),
              sq_nonneg (‖deriv L z‖ - ‖deriv V z‖)]
    _ = c ^ 2 * (3 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
          ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2)) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        rw [integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv L z‖ ^ 2)
          (g := fun z => ‖deriv V z‖ ^ 2) h_integrable_hyp_146 idealDef_208,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv L z‖ ^ 2) iX iL]
    _ ≤ c ^ 2 * (9 * T) := by
        have := hX.2.2
        have := hL.2.2
        have := hV.2.2
        have hs : ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv L z‖ ^ 2) +
            ∫ z in ball (0 : ℂ) 1, ‖deriv V z‖ ^ 2) * 3 ≤ 9 * T := by linarith
        have := sq_nonneg c
        nlinarith

theorem convex_measure_eq_lem_5564 : ConvexMeasureNs2078 := by
  intro hcone h_step_hyp_260 N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := h_step_hyp_260 N n C (max T (N * T))
  obtain ⟨ε, hε, M₀, M₁, h_step_hyp_8892, hM₁, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := MatrixLinearNs1002.norm_le_lem_962 C (E := E)
    fun y B L hB h1 h2 h3 h4 hd v core_arithmetic_eq_lem_15176 => ((hE y B L hB h1 h2 h3 h4 hd).2 v core_arithmetic_eq_lem_15176).1
  have h_step_hyp_44056 : (0 : ℝ) < N * T ^ 2 + 1 := by positivity
  set r : ℝ := ρ / (2 * (N * T ^ 2 + 1)) with h_step_hyp_7974
  have hr : 0 < r := by positivity
  set K : ℝ := M₁ * (1 + r * N * |T|) with h_step_hyp_22068
  have hK : 0 ≤ K := by positivity
  refine ⟨r, hr, 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) + (8 * K / r ^ 3) ^ 2 * (9 * |T|),
    fun X B L V hF h_step_hyp_15584 hV0 htan => ?_⟩
  have zmodDef_48 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => norm_le_lem_504 hF hz
  have hT : 0 ≤ T := (norm_nonneg _).trans (hF.2.1.2.1 0 (mem_closedBall_self zero_le_one))
  have h_step_hyp_35408 : |T| = T := abs_of_nonneg hT
  have h_step_hyp_5936 := hF.2.1.1
  have h_le_hyp_5712 := hF.2.2.2.1
  have polynomial_rings_le_lem_1622 := h_step_hyp_15584.1
  have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖combinatorics_graph_eq_of_finrank_lem L V z‖ ≤ N * T * T := fun z hz =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
      (MatrixLinearNs1002.norm_sum_le_lem_132 (L z a) (V z)).trans (by
        gcongr
        · exact (norm_le_pi_norm (L z) a).trans (hF.2.2.2.2.1 z hz)
        · exact h_step_hyp_15584.2.1 z hz)
  have h_step_hyp_47216 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1, ‖s • combinatorics_graph_eq_of_finrank_lem L V z‖ ≤ ρ := by
    intro s hs z hz
    rw [norm_smul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have h_le_hyp_7764 : 2 * r * (N * T * T) ≤ ρ := by
      rw [h_step_hyp_7974, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [hρ.le, sq_nonneg T]
    calc ‖s‖ * ‖combinatorics_graph_eq_of_finrank_lem L V z‖ ≤ 2 * r * (N * T * T) :=
          mul_le_mul hs' (hcb z hz) (norm_nonneg _) (by positivity)
      _ ≤ ρ := h_le_hyp_7764
  have matrix_linear_exists_lem_288 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z) ∧ ‖E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)‖ ≤ M₁ := by
    intro s hs z hz
    obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := zmodDef_48 z hz
    exact supp_coeff_le_of_mvpoly_poly_lem_80 _ _ _ _ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 (h_step_hyp_47216 s hs z hz) _ (by rw [dist_self]; exact hε.le)
  obtain ⟨W, R, h_analytic_hyp_30, h_step_hyp_44912, hR⟩ := ComplexAnalyticNs24.analytic_norm_exists_lem (F := fun s z => E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)) hr
    (fun s hs z hz => convex_measure_eq_lem_236 (h_step_hyp_5936 z hz) (h_le_hyp_5712 z hz) (polynomial_rings_le_lem_1622 z hz) (matrix_linear_exists_lem_288 s hs z hz).1)
    (fun s hs z hz => (matrix_linear_exists_lem_288 s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have h_mem_hyp_214 := fun z (hz : z ∈ closedBall (0 : ℂ) 1) =>
    hE _ _ _ (zmodDef_48 z hz).1 (zmodDef_48 z hz).2.1 (zmodDef_48 z hz).2.2.1 (zmodDef_48 z hz).2.2.2.1 (zmodDef_48 z hz).2.2.2.2.1
      (zmodDef_48 z hz).2.2.2.2.2
  have h_mem_hyp_344 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ U, C.ConvexMeasureConeNs6 (X z) U →
      U ∈ Submodule.span ℂ (Set.range (Fin.cons (X z) (B z) : Fin (n + 1) → Space2 N)) := fun z hz =>
    ((hcone N n C).2.2 (X z) (zmodDef_48 z hz).1.1).2.2.1 _ (zmodDef_48 z hz).1
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, L z, (0 : ℂ) • combinatorics_graph_eq_of_finrank_lem L V z) = X z := fun z hz => by
    rw [zero_smul]; exact (h_mem_hyp_214 z hz).1
  have val_fld_1424 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (fun s : ℂ => E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)) 0 = V z :=
    fun z hz => convex_measure_prop_of_submodule_lem_2 C (h_mem_hyp_344 z hz) (zmodDef_48 z hz).2.2.2.2.2 hρ (h_mem_hyp_214 z hz).1 (h_mem_hyp_214 z hz).2
      (htan z hz)
  have diff_deriv_eq_lem_12 : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, L w, s • combinatorics_graph_eq_of_finrank_lem L V w)) z‖ ≤
        K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have det_eq_lem_132 : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have h1 := deriv_norm_le_of_diff_lem_6 (E := E) (s := s) (h_step_hyp_5936 z hz').differentiableAt (h_le_hyp_5712 z hz').differentiableAt
      (polynomial_rings_le_lem_1622 z hz').differentiableAt (matrix_linear_exists_lem_288 s det_eq_lem_132 z hz').1.differentiableAt
    have h2 := deriv_norm_le_of_diff_lem_4 (h_le_hyp_5712 z hz').differentiableAt (polynomial_rings_le_lem_1622 z hz').differentiableAt
    have h_step_hyp_58444 : ‖L z‖ ≤ T := hF.2.2.2.2.1 z hz'
    have h_norm_le_hyp_4 : ‖V z‖ ≤ T := h_step_hyp_15584.2.1 z hz'
    have hx := norm_nonneg (deriv X z)
    have hl := norm_nonneg (deriv L z)
    have core_arithmetic_eq_lem_15176 := norm_nonneg (deriv V z)
    have h3 : ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖ ≤ N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      refine h2.trans ?_
      have : ‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖ ≤ T * (‖deriv L z‖ + ‖deriv V z‖) := by nlinarith
      calc (N : ℝ) * (‖deriv L z‖ * ‖V z‖ + ‖L z‖ * ‖deriv V z‖) ≤ N * (T * (‖deriv L z‖ + ‖deriv V z‖)) := by
            gcongr
        _ = _ := by ring
    have h4 : ‖s‖ * ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖ ≤ r * N * T * (‖deriv L z‖ + ‖deriv V z‖) := by
      calc ‖s‖ * ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖ ≤ r * (N * T * (‖deriv L z‖ + ‖deriv V z‖)) :=
            mul_le_mul hs' h3 (norm_nonneg _) hr.le
        _ = _ := by ring
    have h_le_hyp_5624 : 0 ≤ r * N * T := by positivity
    calc ‖deriv (fun w => E (X w, L w, s • combinatorics_graph_eq_of_finrank_lem L V w)) z‖
        ≤ ‖fderiv ℂ E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z)‖ *
          (‖deriv X z‖ + ‖deriv L z‖ + ‖s‖ * ‖deriv (combinatorics_graph_eq_of_finrank_lem L V) z‖) := h1
      _ ≤ M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖)) := by
          gcongr
          exact (matrix_linear_exists_lem_288 s det_eq_lem_132 z hz').2.2
      _ ≤ K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by
          rw [h_step_hyp_22068, h_step_hyp_35408]
          calc M₁ * (‖deriv X z‖ + ‖deriv L z‖ + r * N * T * (‖deriv L z‖ + ‖deriv V z‖))
              ≤ M₁ * ((1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) :=
                mul_le_mul_of_nonneg_left (by nlinarith) hM₁
            _ = M₁ * (1 + r * N * T) * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖) := by ring
  have h_step_hyp_6868 : ∀ c : ℝ, 0 ≤ c → 0 ≤ c ^ 2 * (9 * |T|) := fun c _ => by positivity
  have h_dvd_hyp_118 : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have h_le_hyp_5488 : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have h_step_hyp_38566 := h_step_hyp_6868 (4 * K / r ^ 2) (by positivity)
  have h_eq_hyp_462 := h_step_hyp_6868 (8 * K / r ^ 3) (by positivity)
  have hW' : 4 * M₀ / r ^ 2 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  have hR' : 8 * M₀ / r ^ 3 ≤ 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 + (4 * K / r ^ 2) ^ 2 * (9 * |T|) +
      (8 * K / r ^ 3) ^ 2 * (9 * |T|) := by linarith
  refine ⟨fun s z => E (X z, L z, s • combinatorics_graph_eq_of_finrank_lem L V z), fun t ht z hz => ⟨convex_measure_eq_lem_236 (h_step_hyp_5936 z hz) (h_le_hyp_5712 z hz) (polynomial_rings_le_lem_1622 z hz)
      (matrix_linear_exists_lem_288 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz).1, ?_⟩,
    W, R, ⟨h_analytic_hyp_30, fun z hz => (h_step_hyp_44912 z hz).trans hW', ?_⟩, fun t ht => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := zmodDef_48 z hz
    exact ((hE _ _ _ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628).2 _ (by
      simpa using h_step_hyp_47216 t (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)) z hz)).2.1
  · have := integral_prop_of_deriv_norm_lem_2 (f := W) (c := 4 * K / r ^ 2) hF.2.1 hF.2.2.2 h_step_hyp_15584 fun z hz => by
      have := (hR 0 (mem_ball_self hr)).2.2 z hz _ (diff_deriv_eq_lem_12 z hz)
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 2 := this.1
        _ = _ := by ring
    rw [← h_step_hyp_35408] at this
    linarith
  obtain ⟨h_eq_hyp_5188, h_norm_le_hyp_36, h_step_hyp_33862⟩ := hR t ht
  refine ⟨⟨h_eq_hyp_5188, fun z hz => (h_norm_le_hyp_36 z hz).1.trans hR', ?_⟩, fun z hz => ?_, ?_, ?_⟩
  · have := integral_prop_of_deriv_norm_lem_2 (f := R t) (c := 8 * K / r ^ 3) hF.2.1 hF.2.2.2 h_step_hyp_15584 fun z hz => by
      have := h_step_hyp_33862 z hz _ (diff_deriv_eq_lem_12 z hz)
      calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv L z‖ + ‖deriv V z‖)) / r ^ 3 := this.2
        _ = _ := by ring
    rw [← h_step_hyp_35408] at this
    linarith
  · have := (h_norm_le_hyp_36 z hz).2
    rw [hF0 z hz, val_fld_1424 z hz] at this
    exact this
  · have h0 : combinatorics_graph_eq_of_finrank_lem L V 0 = 0 := by
      funext a
      simp [combinatorics_graph_eq_of_finrank_lem, hV0]
    simp only [h0, smul_zero]
    exact (h_mem_hyp_214 0 (mem_closedBall_self zero_le_one)).1
  · have h0 := mem_closedBall_self (zero_le_one : (0 : ℝ) ≤ 1) (x := (0 : ℂ))
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds 0 one_pos
    exact convex_measure_prop_of_submodule_lem C (h_step_hyp_5936 0 h0) (h_le_hyp_5712 0 h0) (polynomial_rings_le_lem_1622 0 h0) hV0
      (Filter.mem_of_superset hnhds fun z hz => htan z hz)
      (Filter.mem_of_superset hnhds fun z hz => (h_mem_hyp_214 z hz).1) (h_mem_hyp_344 0 h0) (zmodDef_48 0 h0).2.2.2.2.2 hρ
      (h_mem_hyp_214 0 h0).1 (h_mem_hyp_214 0 h0).2 t

end Arithmetic2.Hyperbolic
