import Proofs.MatrixLinear.ZMvpolyPolyEq
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208
import Proofs.PolynomialRings.CoreArithmeticNs3500CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.CoreArithmeticNs226
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.Z.ConvexMeasureSitesNs
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {s : ℕ} {w : LinearRecurrenceNs138 s}

lemma complex_analytic_exists_lem_24 {κ : Type} [Fintype κ] (η : κ → ℂ) : ∃ (s : ℕ) (I : Fin s → κ), PolynomialRingsNs852 η I := by
  classical
  let P := fun s => ∃ I : Fin s → κ, AlgebraicIndependent ℚ (η ∘ I)
  obtain ⟨I, h⟩ := Nat.findGreatest_spec (P := P) (Fintype.card κ).zero_le ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  refine ⟨_, I, h, fun j => not_not.1 fun c => ?_⟩
  have a : AlgebraicIndependent ℚ (η ∘ fun b => (_root_.finSuccEquiv _ b).elim j I) := by
    convert (AlgebraicIndependent.option_iff.2 ⟨h, c⟩).comp _ (_root_.finSuccEquiv _).injective using 1
    ext b
    simp only [Function.comp_apply]
    cases _root_.finSuccEquiv _ b <;> rfl
  exact (Nat.le_findGreatest (P := P) ((Fintype.card_fin _).symm.trans_le
    (Fintype.card_le_of_injective _ a.injective.of_comp)) ⟨_, a⟩).not_gt (Nat.lt_succ_self _)
lemma sum_eq_of_diff_on_diff_lem {ι : Type} {f : ι → LinearRecurrenceNs138 s → ℂ} {u : ι → ℝ} {r : ℝ} (abelianHeightsDef_526 : 0 < r) (hu : Summable u)
    (d : ∀ i, DifferentiableOn ℂ (f i) (ball w r)) (b : ∀ i, ∀ z ∈ ball w r, ‖f i z‖ ≤ u i) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) w :=
  MatrixLinearNs642.MatrixLinearNs844.matrix_linear_prop_of_diff_on_diff_lem abelianHeightsDef_526 (continuousOn_tsum (fun i => (d i).continuousOn) hu b) fun _ hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => MatrixLinearNs642.MatrixLinearNs844.poly_eq_lem_2 (d i) hx j) isOpen_ball fun i _ ht => b i _ (MatrixLinearNs642.MatrixLinearNs844.matrix_eq_lem_724 hx ht)
lemma complex_analytic_eventually_lem_34 {κ : Type} [Fintype κ] {β : LinearRecurrenceNs138 s → κ → ℂ} (a : AnalyticAt ℂ β w) (i : ℕ) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ᶠ w' in 𝓝 w, ∀ j, MatrixLinearNs84 (submodule_eq_lem_354 s) i (fun w => β w j) w' x := by
  have : Finite {l : List (Fin s) // l.length ≤ i} := List.finite_length_le (Fin s) i
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : κ × {l : List (Fin s) // l.length ≤ i} => ‖abs_lt_lem_58 (submodule_eq_lem_354 s) q.2.1 (fun w => β w q.1) w‖
  exact ⟨1 + |B|, le_add_of_nonneg_right (abs_nonneg B), (eventually_all.2 fun q : κ × {l : List (Fin s) // l.length ≤ i} =>
    (matrix_linear_prop_of_cont_deriv_lem analyticAt_const (analyticAt_pi_iff.1 a q.1) q.2.1).continuousAt.norm.eventually_le_const
      (((hB q).trans (le_abs_self B)).trans_lt (lt_one_add _))).mono fun _ h j l hl => h (j, ⟨l, hl⟩)⟩

variable {D : PolynomialRingsNs280} {M M' : ℕ} {γ δ : matrixLinearDef_768 D.n} {x p : IsPolynomialRingsEqPred490 D.n ℝ}
lemma core_arithmetic_le_lem_6248 (h : M' ∣ M) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M' := core_arithmetic_exists_lem_1084 g fun i j => (Int.natCast_dvd_natCast.2 h).trans (core_arithmetic_mem_lem_1012 g i j)
lemma computable_eq_lem_18 {a : matrixLinearDef_768 D.n → ℂ} (M0 : 0 < M') (h : Summable fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M' => a γ) (a1 : a 1 ≠ 0) :
    ∃ M, 0 < M ∧ M' ∣ M ∧ ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, a γ ≠ 0 := by
  have b := (summable_subtype_iff_indicator (f := a) (s := (D.core_arithmetic_eq_of_matrix_lem_476 M' : Set _))).1 h
  obtain ⟨t, ht⟩ := b.tsum_vanishing (ball_mem_nhds 0 (norm_pos_iff.2 a1))
  obtain ⟨B, hB⟩ := Finite.exists_le fun q : t × Fin D.n × Fin D.n => ((q.1.1.1 - 1) q.2.1 q.2.2).natAbs
  refine ⟨M' * (B + 1), by positivity, dvd_mul_right _ _, fun e => ?_⟩
  have := ht (D.core_arithmetic_eq_of_matrix_lem_476 (M' * (B + 1)) \ {1}) (Set.disjoint_left.2 fun γ g c => g.2 (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (core_arithmetic_mem_lem_1012 g.1 i j) ((hB (⟨γ, c⟩, i, j)).trans_lt (by rw [Int.natAbs_natCast]; nlinarith))))))
  have e2 := Summable.tsum_union_disjoint (s := {1}) (t := D.core_arithmetic_eq_of_matrix_lem_476 (M' * (B + 1)) \ {1}) Set.disjoint_sdiff_right (b.subtype _) (b.subtype _)
  rw [Set.union_diff_cancel (Set.singleton_subset_iff.2 (one_mem _)), tsum_singleton, Set.indicator_of_mem (one_mem _)] at e2
  have matrix_linear_eq_lem_9940 : ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 (M' * (B + 1)), (D.core_arithmetic_eq_of_matrix_lem_476 M' : Set _).indicator a γ = 0 :=
    (tsum_congr fun γ => Set.indicator_of_mem (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) γ.2) a).trans e
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right (e2.symm.trans matrix_linear_eq_lem_9940), norm_neg] at this
  exact this.false

variable (c : ComplexAnalyticNs30 D) {z z' : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N}
def complexAnalyticDef_112 (γ : matrixLinearDef_768 D.n) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (w : LinearRecurrenceNs138 s) : LinearRecurrenceNs138 c.N := c.cd (arithmeticAction γ (c.pt (z w)))
open Classical in
def core_arithmetic_eq_lem_20320 (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (w : LinearRecurrenceNs138 s) : ℂ :=
  if ∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W then F z w else 0
variable {c}
lemma complex_analytic_mem_lem_156 {v : LinearRecurrenceNs138 c.N} (h : v ∈ c.Ω) : c.pt v ∈ D.X := (c.bij.1 v h).1
lemma complex_analytic_mem_lem_84 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : z w ∈ c.Ω) : complexAnalyticDef_112 c γ z w ∈ c.Ω ∧ c.pt (complexAnalyticDef_112 c γ z w) = arithmeticAction γ (c.pt (z w)) :=
  ⟨(c.bij.2 _ (polynomial_rings_mem_lem_224 g (complex_analytic_mem_lem_156 h))).1, (c.bij.2 _ (polynomial_rings_mem_lem_224 g (complex_analytic_mem_lem_156 h))).2.1⟩
lemma complex_analytic_eventually_lem_4 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : z w ∈ c.Ω) (a : AnalyticAt ℂ z w) : AnalyticAt ℂ (complexAnalyticDef_112 c γ z) w :=
  (c.artin_galois_prop_lem_1672 γ (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 g) _ h).comp a
lemma matrix_linear_eq_of_mvpoly_poly_lem_8 (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (b : D.Base M θ 𝒯) {c₀ : κ}
    (a : AnalyticAt ℂ z w) (a' : AnalyticAt ℂ z' w) (h : z w ∈ c.Ω) (n : θ (c.pt (z w)) c₀ ≠ 0) (e : z' w = z w)
    (r : ∀ᶠ w' in 𝓝 w, linear_recurrence_le_lem θ c₀ (c.pt (z' w')) = linear_recurrence_le_lem θ c₀ (c.pt (z w'))) : z' =ᶠ[𝓝 w] z := by
  obtain ⟨ψ, -, k, -⟩ := artin_galois_eq_lem_6632 D M κ θ 𝒯 M0 LinearRecurrenceNs110 b c c₀ _ h n
  filter_upwards [r, a.continuousAt.eventually k, a'.continuousAt.eventually (e.symm ▸ k)] with w' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  rw [← linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
variable {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {F : (LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) → LinearRecurrenceNs138 s → ℂ}
lemma sum_eventually_lem_6 (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (e : z =ᶠ[𝓝 w] z') : core_arithmetic_eq_lem_20320 c W F z w = core_arithmetic_eq_lem_20320 c W F z' w := by
  rw [core_arithmetic_eq_lem_20320, core_arithmetic_eq_lem_20320, hF _ _ _ e, eventually_congr (e.mono fun w' h => by rw [h])]
lemma complex_analytic_prop_of_sum_lem (hF : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w) (g : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (h : ∀ᶠ w' in 𝓝 w, z w' ∈ c.Ω)
    (e : z' =ᶠ[𝓝 w] complexAnalyticDef_112 c δ z) : ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c W F (complexAnalyticDef_112 c γ z') w = ∑' γ : D.core_arithmetic_eq_of_matrix_lem_476 M, core_arithmetic_eq_lem_20320 c W F (complexAnalyticDef_112 c γ z) w := by
  rw [← (Equiv.mulRight (⟨δ, g⟩ : D.core_arithmetic_eq_of_matrix_lem_476 M)).tsum_eq fun γ => core_arithmetic_eq_lem_20320 c W F (complexAnalyticDef_112 c γ z) w]
  refine tsum_congr fun γ => sum_eventually_lem_6 hF ((h.and e).mono fun w' k => congrArg c.cd ?_)
  rw [k.2, (complex_analytic_mem_lem_84 g k.1).2, ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]; rfl
lemma diff_on_diff_prop_lem_22 {U : MatrixLinearNs1520 D.n} {r : ℝ} (hF : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w)
    (h : ∀ w' ∈ ball w r, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω) : DifferentiableOn ℂ (core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) F z) (ball w r) := by
  by_cases k : ∃ w₁ ∈ ball w r, ∀ᶠ w' in 𝓝 w₁, c.pt (z w') ∈ D.submoduleAbsDef U p
  · obtain ⟨w₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k
    have m : ∀ w' ∈ ball w r, c.pt (z w') ∈ D.submoduleAbsDef U p := fun w' hw => ⟨complex_analytic_mem_lem_156 (h w' hw).2,
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun w' => φ (c.pt (z w') - p))
          (fun w' hw => ((LinearMap.toContinuousLinearMap φ).analyticAt _).comp (((c.matrix_linear_eq_lem_6810.1 _ (h w' hw).2).comp
            (h w' hw).1.restrictScalars).sub analyticAt_const)) (convex_ball w r).isPreconnected linear_recurrence_eq_lem_486
          (linear_recurrence_eq_lem_500.mono fun w' k => (Submodule.mem_dualAnnihilator φ).1 hφ _ k.2) hw⟩
    exact DifferentiableOn.congr (fun w' hw => (hF z w' (h w' hw).1 (h w' hw).2).differentiableAt.differentiableWithinAt)
      fun w' hw => if_pos (mem_of_superset (isOpen_ball.mem_nhds hw) m)
  · exact (differentiableOn_const 0).congr fun w' hw => if_neg fun q => k ⟨w', hw, q⟩

variable {C : D.LinearRecurrenceNs6} {a : ℕ} {𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ} {c₀ : Fin (C.r M)} {β : LinearRecurrenceNs138 s → Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ}
variable (c z 𝒜 c₀ β) in
def SchemesCurvesNs922 (w : LinearRecurrenceNs138 s) : Prop := ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ z w' ∧ z w' ∈ c.Ω ∧ C.θ M (c.pt (z w')) c₀ ≠ 0 ∧ IsConvexMeasureLePred C M 𝒜 c₀ (c.pt (z w')) = β w'
lemma complex_analytic_eq_lem_756 {α : CoreArithmeticNs1920 D.n ℚ} (h : D.MatrixLinearNs62 D α) (g : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : x ∈ D.X) (i j : Fin (C.r 3)) :
    linear_recurrence_le_lem (C.θ 3) i (matrix_linear_eq_lem_120 D (submoduleDef_162 δ * α) x) j = linear_recurrence_le_lem (C.θ 3) i (matrix_linear_eq_lem_120 D α x) j := by
  rw [submodule_eq_lem_418, core_arithmetic_mem_lem_614]
  exact core_arithmetic_eq_lem_20128 (core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) g (core_arithmetic_mem_lem_602 h m)) i j
variable (L : ConvexMeasureCellNs8 M 𝒜)
include L
lemma IsAbsAbsLePred (C : D.LinearRecurrenceNs6) : D.Base M (C.θ M) (C.𝒯 M) := (C.base M L.1 (primeCardDef L)).1
lemma prime_spectrum_ideal_norm_ideal_le_lem_2 (i : Fin a) : D.MatrixLinearNs62 D (𝒜 i) := L.2.1.elim fun _ h => (h.2 i).1.1
lemma abs_eq_lem_1506 (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : x ∈ D.X) : IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) = IsConvexMeasureLePred C M 𝒜 c₀ x := by
  ext (j | ⟨i, j, j'⟩)
  · exact core_arithmetic_eq_lem_20128 (core_arithmetic_prop_lem_226 (IsAbsAbsLePred L C) g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  rw [← core_arithmetic_mem_lem_614]
  exact (congrArg (linear_recurrence_le_lem (C.θ 3) j · j') ((submodule_eq_lem_418 _ _ x).symm.trans (congrArg (matrix_linear_eq_lem_120 D · x) e))).trans (complex_analytic_eq_lem_756 (prime_spectrum_ideal_norm_ideal_le_lem_2 L i) d m j j')
lemma SchemesCurvesNs922.matrix_linear_eq_lem_120 (h : SchemesCurvesNs922 c z 𝒜 c₀ β w) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : SchemesCurvesNs922 c (complexAnalyticDef_112 c γ z) 𝒜 c₀ β w := h.mono fun w' k => by
  rw [(complex_analytic_mem_lem_84 g k.2.1).2, abs_eq_lem_1506 L g (complex_analytic_mem_lem_156 k.2.1)]
  exact ⟨complex_analytic_eventually_lem_4 g k.2.1 k.1, (complex_analytic_mem_lem_84 g k.2.1).1, (core_arithmetic_ne_zero_lem_678 (core_arithmetic_prop_lem_226 (IsAbsAbsLePred L C) g (complex_analytic_mem_lem_156 k.2.1)) c₀).2 k.2.2.1, k.2.2.2⟩
lemma SchemesCurvesNs922.matrix_linear_eq_of_mvpoly_poly_lem_8 (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (h : SchemesCurvesNs922 c z 𝒜 c₀ β w) (h' : SchemesCurvesNs922 c z' 𝒜 c₀ β w) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, z' =ᶠ[𝓝 w] complexAnalyticDef_112 c γ z := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h.self_of_nhds
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h'.self_of_nhds
  obtain ⟨γ, g, e⟩ := ((IsAbsAbsLePred L C).sep _ (complex_analytic_mem_lem_156 a2) _ (complex_analytic_mem_lem_156 polynomial_rings_eq_lem_4406)).1 (matrix_linear_prop_lem_1048 a3 polynomial_rings_eq_lem_3516 fun j => congrFun (polynomial_rings_exists_lem_690.trans polynomial_rings_le_lem_1128.symm) (.inl j))
  obtain ⟨d1, d2, d3, -⟩ := (h.matrix_linear_eq_lem_120 L g).self_of_nhds
  exact ⟨γ, g, CoreArithmeticNs226.matrix_linear_eq_of_mvpoly_poly_lem_8 artin_galois_eq_lem_6632 L.1 (primeCardDef L) (IsAbsAbsLePred L C) d1 mvpoly_poly_eq_lem_1986 d2 d3 ((c.bij.1 _ polynomial_rings_eq_lem_4406).2.symm.trans (congrArg c.cd e))
    ((h'.and (h.matrix_linear_eq_lem_120 L g)).mono fun w' k => funext fun j => congrFun (k.1.2.2.2.trans k.2.2.2.2.symm) (.inl j))⟩
lemma lift (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {T} (hT : T ∈ C.𝒯 M) {I} (h : CoreArithmeticStepNs2 (IsConvexMeasureLePred C M 𝒜 c₀ p) I β w)
    (n : ∏ i ∈ T, β w (.inl i) ≠ 0) (m : x ∈ D.X) (x0 : C.θ M x c₀ ≠ 0) (e : IsConvexMeasureLePred C M 𝒜 c₀ x = β w) :
    ∃ z, SchemesCurvesNs922 c z 𝒜 c₀ β w ∧ z w = c.cd x := by
  obtain ⟨v1, v2, -⟩ := c.bij.2 x m
  obtain ⟨ψ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := artin_galois_eq_lem_6632 D M _ _ _ L.1 (primeCardDef L) (IsAbsAbsLePred L C) c c₀ _ v1 (by rwa [v2])
  have e' : β w ∘ .inl = linear_recurrence_le_lem (C.θ M) c₀ (c.pt (c.cd x)) := by rw [v2, ← e]; rfl
  have a0 := fun j => analyticAt_pi_iff.1 h.1 (.inl j)
  have a1 : AnalyticAt ℂ (fun w' => β w' ∘ .inl) w := analyticAt_pi_iff.2 a0
  have a2 := linear_recurrence_eq_lem_486.comp_of_eq a1 e'
  have z0 : ψ (β w ∘ .inl) = c.cd x := e' ▸ linear_recurrence_eq_lem_500.self_of_nhds
  refine ⟨fun w' => ψ (β w' ∘ .inl), ?_, z0⟩
  filter_upwards [a2.eventually_analyticAt, a2.continuousAt.eventually (c.op.1.mem_nhds (z0.symm ▸ v1 :)), h.2,
    a1.continuousAt.eventually (e'.symm ▸ linear_recurrence_eq_lem_320 :), (Finset.analyticAt_fun_prod T fun j _ => a0 j).continuousAt.eventually_ne n]
    with w' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402
  obtain ⟨x', m', n', e⟩ := (core_arithmetic_eq_of_matrix_lem_476 D C M a 𝒜 c₀ L p hp p0).1 _ polynomial_rings_eq_lem_3516.1 ⟨T, hT, core_arithmetic_le_lem_4402⟩
  have r := (polynomial_rings_exists_lem_690 ⟨x', m', n', by rw [← e]; rfl⟩).trans (congrArg (· ∘ Sum.inl) e.symm)
  have polynomial_rings_not_lem_24 : C.θ M (c.pt (ψ (β w' ∘ .inl))) c₀ ≠ 0 := (div_ne_zero_iff.1 ((congrFun r c₀).trans_ne (div_ne_zero n' n'))).1
  obtain ⟨γ, g, e2⟩ := ((IsAbsAbsLePred L C).sep _ m' _ (complex_analytic_mem_lem_156 polynomial_rings_eq_lem_4406)).1 (matrix_linear_prop_lem_1048 n' polynomial_rings_not_lem_24 (congrFun r))
  exact ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_not_lem_24, ((congrArg _ e2).trans (abs_eq_lem_1506 L g m')).trans e⟩

end PureShimura.Z.CoreArithmeticNs226
