import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace CombinatoricsGraphNs500

theorem core_arithmetic_eq_lem_23912 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x = g' x) : U.mass_2 g = U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  congr 1
  funext ξ
  exact tsum_congr fun x => hg x.1 x.2.1

theorem fin_place_log_sum_exists_lem_2 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞}
    (hg : ∀ x ∈ U.Ω, g x ≤ g' x) : U.mass_2 g ≤ U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => hg x.1 x.2.1

theorem matrix_linear_eq_lem_2422 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.mass_2 (fun x => c * g x) = c * U.mass_2 g := by
  unfold MatrixLinearNs626.mass_2
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem combinatorics_graph_eq_lem_4446 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : X → ℝ≥0∞) : U.mass_2 (fun x => g x * c) = U.mass_2 g * c := by
  rw [mul_comm, ← matrix_linear_eq_lem_2422 U c hc]
  congr 1
  funext x
  exact mul_comm _ _

theorem diff_prod_mem_lem {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space2 m → ℂ} {w₀ : Space2 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) w₀ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

theorem diff_sum_mem_lem_2 {m : ℕ} {ι : Type} (s : Finset ι) {f : ι → Space2 m → ℂ} {w₀ : Space2 m}
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w₀) :
    DifferentiableAt ℂ (fun w => ∑ i ∈ s, f i w) w₀ :=
  DifferentiableAt.fun_sum hf

theorem diff_eq_lem_50 {m : ℕ} (a b : Fin m) (w₀ : Space2 m) :
    DifferentiableAt ℂ (fun w : Space2 m => (![w a, w b] : Space2 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) a w₀
  · exact differentiableAt_apply (𝕜 := ℂ) b w₀

theorem diff_eq_lem_40 (c : ℂ) (w₀ : Space2 1) :
    DifferentiableAt ℂ (fun w : Space2 1 => (![w 0, c] : Space2 2)) w₀ := by
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
  · exact differentiableAt_const c

theorem diff_det_eq_of_matrix_lem_2 {g : ℕ} {M : Space2 1 → Matrix (Fin g) (Fin g) ℂ} {w₀ : Space2 1}
    (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) w₀) :
    DifferentiableAt ℂ (fun w => (M w).det) w₀ := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact diff_sum_mem_lem_2 _ fun s _ =>
    (differentiableAt_const _).mul (diff_prod_mem_lem _ fun i _ => hM _ _)

def contMatrixDetDef {Y : Type} {g : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) : ℂ :=
  (Matrix.of fun i j => h i (y j)).det

theorem cont_norm_eq_lem_10 {X : Type} [TopologicalSpace X] {s : Set X} {F : X → ℂ} {r : X → ℝ}
    (hF : ContinuousOn F s) (hr : ContinuousOn r s) :
    ContinuousOn (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) s := by
  have he : (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (r z)) =
      fun z => ((‖F z‖₊ ^ 2 * (r z).toNNReal : NNReal) : ℝ≥0∞) := by
    funext z
    simp [ENNReal.ofReal, enorm_eq_nnnorm]
  rw [he]
  exact ENNReal.continuous_coe.comp_continuousOn
    (((continuous_nnnorm.comp_continuousOn hF).pow 2).mul
      (continuous_real_toNNReal.comp_continuousOn hr))

theorem combinatorics_graph_exists_lem_422 (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] {n : ℕ}
    {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {x : X} (hx : x ∈ U.Ω) :
    ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
  obtain ⟨-, -, -, -, h5, -, -, -⟩ := h_coeff_eq_hyp_48 n X U hU
  have h0 : U.ComplexAnalyticNs154 fun _ => 0 := fun O σ _ => differentiableOn_const (0 : ℂ)
  obtain ⟨O, σ, h1, h2, h3, -⟩ := (h5 _).1 h0 x hx
  exact ⟨O, σ, h1, h2, h3⟩

theorem diff_eq_of_cont_lem_2 (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] {n m : ℕ} {U : MatrixLinearNs626 X n}
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) {ρ : Space2 m → X} {A : Space2 m → Space2 n}
    {w₀ : Space2 m} (hρ : ContinuousAt ρ w₀) (hA : DifferentiableAt ℂ A w₀)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 w₀, ρ w ∈ U.Ω ∧ U.p (ρ w) = A w) :
    DifferentiableAt ℂ (fun w => f (ρ w)) w₀ := by
  obtain ⟨-, -, -, h4, h5, -, -, -⟩ := h_coeff_eq_hyp_48 n X U hU
  have hx : ρ w₀ ∈ U.Ω := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.1
  obtain ⟨O, σ, hσ, h_step_hyp_11210, h_step_hyp_32424, hd⟩ := (h5 f).1 hf (ρ w₀) hx
  have h_ne_zero_hyp_1368 : A w₀ = U.p (ρ w₀) := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.2.symm
  have ht : Tendsto ρ (𝓝 w₀) (𝓝[U.Ω] (ρ w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hρ, matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw => hw.1⟩
  have h_eq_hyp_1048 : ∀ᶠ x in 𝓝[U.Ω] (ρ w₀), σ (U.p x) = x := by
    have := h4 O σ hσ _ h_step_hyp_11210
    rwa [h_step_hyp_32424] at this
  have h_step_hyp_57086 : DifferentiableAt ℂ (f ∘ σ) (A w₀) := by
    rw [h_ne_zero_hyp_1368]
    exact hd.differentiableAt (hσ.1.mem_nhds h_step_hyp_11210)
  refine (h_step_hyp_57086.comp w₀ hA).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually h_eq_hyp_1048, matrix_linear_eq_of_mvpoly_poly_lem_12] with w h1 h2
  simp only [Function.comp_apply]
  rw [← h2.2, h1]

theorem schemes_curves_eq_of_surj_scheme_lem (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2} {q : Y → B} (hS : PolynomialRingsNs1672 C T q)
    {O : Set (Space2 1)} {σ : Space2 1 → B} (hσ : C.IsDiffOnDiffMemPred O σ) {w₀ : Space2 1} (hw₀ : w₀ ∈ O)
    {y₁ : Y} (hy₁ : y₁ ∈ T.Ω) (hq : q y₁ = σ w₀) :
    ∃ τ : Space2 1 → Y, τ w₀ = y₁ ∧ ContinuousAt τ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, τ w ∈ T.Ω ∧ q (τ w) = σ w ∧ T.p (τ w) = ![w 0, T.p y₁ 1] := by
  obtain ⟨hC, hT, hqc, h_lt_hyp_1882, -⟩ := hS
  obtain ⟨O', τ', hτ', h_step_hyp_61972, h_step_hyp_46440⟩ := combinatorics_graph_exists_lem_422 h_coeff_eq_hyp_48 hT hy₁
  obtain ⟨-, -, -, h4, -, -, -, -⟩ := h_coeff_eq_hyp_48 1 B C hC
  have h_step_hyp_30942 : C.p (σ w₀) = w₀ := (hσ.2.2 w₀ hw₀).2
  let L : Space2 1 → Space2 2 := fun w => ![w 0, T.p y₁ 1]
  have hLc : Continuous L := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const
  have h_le_hyp_4022 : L w₀ = T.p y₁ := by
    funext i
    fin_cases i
    · show w₀ 0 = T.p y₁ 0
      rw [(h_lt_hyp_1882 y₁ hy₁).2, hq, h_step_hyp_30942]
    · rfl
  have h_eq_hyp_4800 : O' ∈ 𝓝 (L w₀) := hτ'.1.mem_nhds (h_le_hyp_4022 ▸ h_step_hyp_61972)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 w₀, L w ∈ O' := hLc.continuousAt.preimage_mem_nhds h_eq_hyp_4800
  have h_eq_hyp_2388 : ContinuousAt (fun w => τ' (L w)) w₀ :=
    (hτ'.2.1.continuousAt h_eq_hyp_4800).comp hLc.continuousAt
  have h_le_hyp_8702 : τ' (L w₀) = y₁ := by rw [h_le_hyp_4022, h_step_hyp_46440]
  have h_eventually_hyp_228 : ∀ᶠ w in 𝓝 w₀, τ' (L w) ∈ T.Ω ∧ T.p (τ' (L w)) = L w :=
    matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw => hτ'.2.2 _ hw
  have h_eq_hyp_8490 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝 y₁) := by
    rw [← h_le_hyp_8702]
    exact h_eq_hyp_2388
  have h1 : Tendsto (fun w => τ' (L w)) (𝓝 w₀) (𝓝[T.Ω] y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨h_eq_hyp_8490, h_eventually_hyp_228.mono fun w hw => hw.1⟩
  have ht : Tendsto (fun w => q (τ' (L w))) (𝓝 w₀) (𝓝[C.Ω] (σ w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h_eventually_hyp_228.mono fun w hw => (h_lt_hyp_1882 _ hw.1).1⟩
    rw [← hq]
    exact (hqc y₁ hy₁).tendsto.comp h1
  refine ⟨fun w => τ' (L w), h_le_hyp_8702, h_eq_hyp_2388, ?_⟩
  filter_upwards [h_eventually_hyp_228, ht.eventually (h4 O σ hσ w₀ hw₀)] with w hw hw'
  refine ⟨hw.1, ?_, hw.2⟩
  have hp : C.p (q (τ' (L w))) = w := by
    funext i
    rw [Fin.fin_one_eq_zero i, ← (h_lt_hyp_1882 _ hw.1).2, hw.2]
    rfl
  rw [← hw', hp]

theorem cont_eventually_lem_20 (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2} {q : Y → B} (hS : PolynomialRingsNs1672 C T q)
    {O : Set (Space2 1)} {σ : Space2 1 → B} (hσ : C.IsDiffOnDiffMemPred O σ) {w₀ : Space2 1} (hw₀ : w₀ ∈ O)
    {ι : Type} [Finite ι] {y : ι → Y} (hy : ∀ j, y j ∈ T.Ω ∧ q (y j) = σ w₀) :
    ∃ polynomialRingsDef_766 : Space2 1 → ι → Y, polynomialRingsDef_766 w₀ = y ∧ ContinuousAt polynomialRingsDef_766 w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ j,
      polynomialRingsDef_766 w j ∈ T.Ω ∧ q (polynomialRingsDef_766 w j) = σ w ∧ T.p (polynomialRingsDef_766 w j) = ![w 0, T.p (y j) 1] := by
  choose τ h1 h2 h3 using fun j => schemes_curves_eq_of_surj_scheme_lem h_coeff_eq_hyp_48 hS hσ hw₀ (hy j).1 (hy j).2
  exact ⟨fun w j => τ j w, funext h1, continuousAt_pi.2 h2, eventually_all.2 h3⟩

theorem combinatorics_graph_prop_of_cont_lem (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2} {q : Y → B} {N : ℕ}
    (hP : (IsMvpolyPolyAbsMemPred C T q N).IsMvpolyPolyAbsNeZeroPred2) {F : B × (Fin N → Y) → ℂ}
    (hF : (IsMvpolyPolyAbsMemPred C T q N).ComplexAnalyticNs154 F) {O : Set (Space2 1)} {σ : Space2 1 → B}
    (hσ : C.IsDiffOnDiffMemPred O σ) {w₀ : Space2 1} (hw₀ : w₀ ∈ O) {polynomialRingsDef_766 : Space2 1 → Fin N → Y}
    {c : Fin N → ℂ} (hc : ContinuousAt polynomialRingsDef_766 w₀)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 w₀, ∀ j, polynomialRingsDef_766 w j ∈ T.Ω ∧ q (polynomialRingsDef_766 w j) = σ w ∧ T.p (polynomialRingsDef_766 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => F (σ w, polynomialRingsDef_766 w)) w₀ := by
  have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
  refine diff_eq_of_cont_lem_2 h_coeff_eq_hyp_48 hP hF (ρ := fun w => (σ w, polynomialRingsDef_766 w))
    (A := fun w => (Fin.cons (w 0) c : Space2 (N + 1)))
    ((hσ.2.1.continuousAt hO).prodMk hc) ?_ ?_
  · refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiableAt_apply (𝕜 := ℂ) (0 : Fin 1) w₀
    · simpa using differentiableAt_const (c j)
  · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hO] with w h1 h2
    obtain ⟨h3, h4⟩ := hσ.2.2 w h2
    refine ⟨⟨h3, fun j => ⟨(h1 j).1, (h1 j).2.1⟩⟩, ?_⟩
    show (Fin.cons (C.p (σ w) 0) fun j => T.p (polynomialRingsDef_766 w j) 1 : Space2 (N + 1)) = Fin.cons (w 0) c
    rw [h4]
    congr 1
    funext j
    exact (h1 j).2.2

theorem combinatorics_graph_prop_of_cont_lem_2 (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2} {q : Y → B} {g l : ℕ}
    (hP : (IsMvpolyPolyAbsMemPred C T q (l * g)).IsMvpolyPolyAbsNeZeroPred2) {F : B × (Fin (l * g) → Y) → ℂ}
    (hF : (IsMvpolyPolyAbsMemPred C T q (l * g)).ComplexAnalyticNs154 F) {O : Set (Space2 1)} {σ : Space2 1 → B}
    (hσ : C.IsDiffOnDiffMemPred O σ) {w₀ : Space2 1} (hw₀ : w₀ ∈ O) {polynomialRingsDef_766 : Space2 1 → Fin g → Y}
    {c : Fin g → ℂ} (hc : ContinuousAt polynomialRingsDef_766 w₀)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 w₀, ∀ j, polynomialRingsDef_766 w j ∈ T.Ω ∧ q (polynomialRingsDef_766 w j) = σ w ∧ T.p (polynomialRingsDef_766 w j) 1 = c j) :
    DifferentiableAt ℂ (fun w => det_sum_eq_of_matrix_lem (l := l) (fun z => F (σ w, z)) (polynomialRingsDef_766 w)) w₀ := by
  unfold det_sum_eq_of_matrix_lem
  refine diff_sum_mem_lem_2 _ fun s _ => DifferentiableAt.const_mul ?_ _
  exact combinatorics_graph_prop_of_cont_lem h_coeff_eq_hyp_48 hP hF hσ hw₀
    (polynomialRingsDef_766 := fun w j => polynomialRingsDef_766 w (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (c := fun j => c (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
    (continuousAt_pi.2 fun j => continuousAt_pi.1 hc _) (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw j => hw _)

theorem diff_eq_of_cont_lem_6 (h_coeff_eq_hyp_48 : IsMvpolyPolyDerivNeZeroPred) {Y : Type} [TopologicalSpace Y] {T : MatrixLinearNs626 Y 2}
    (hT : T.IsMvpolyPolyAbsNeZeroPred2) {g : ℕ} {h : Fin g → Y → ℂ} (hh : ∀ i, T.ComplexAnalyticNs154 (h i))
    {polynomialRingsDef_766 : Space2 1 → Fin g → Y} {c : Fin g → ℂ} {w₀ : Space2 1} (hc : ContinuousAt polynomialRingsDef_766 w₀)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 w₀, ∀ j, polynomialRingsDef_766 w j ∈ T.Ω ∧ T.p (polynomialRingsDef_766 w j) = ![w 0, c j]) :
    DifferentiableAt ℂ (fun w => contMatrixDetDef h (polynomialRingsDef_766 w)) w₀ :=
  diff_det_eq_of_matrix_lem_2 (M := fun w => Matrix.of fun i j => h i (polynomialRingsDef_766 w j)) fun i j =>
    diff_eq_of_cont_lem_2 h_coeff_eq_hyp_48 hT (hh i) (continuousAt_pi.1 hc j) (diff_eq_lem_40 (c j) w₀)
      (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun w hw => hw j)

theorem combinatorics_graph_prop_lem_398 {Y : Type} {g l : ℕ} (h : Fin g → Y → ℂ) (y : Fin g → Y) :
    det_sum_eq_of_matrix_lem (l := l) (fun z : Fin (l * g) → Y => ∏ j, h (finProdFinEquiv.symm j).2 (z j)) y =
      contMatrixDetDef h y ^ l := by
  unfold det_sum_eq_of_matrix_lem contMatrixDetDef
  have key : ∀ s : Fin l → Equiv.Perm (Fin g),
      (∏ j : Fin (l * g), h (finProdFinEquiv.symm j).2
        (y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) =
        ∏ m, ∏ i, h i (y (s m i)) := by
    intro s
    rw [Equiv.prod_comp finProdFinEquiv.symm (fun p => h p.2 (y (s p.1 p.2))),
      Fintype.prod_prod_type]
  simp_rw [key, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (m : Fin l) (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ i, h i (y (τ i)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Matrix.det_transpose,
    Matrix.det_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end CombinatoricsGraphNs500

theorem CombinatoricsGraphNs500 : IsLinearRecurrenceEqPred192 := by
  intro hL h_step_hyp_35208 hPL hAB g l B Y _ _ C T q h H hS hh hbasis t
  classical
  have h_coeff_eq_hyp_48 := hL.deriv_sum_eq_of_analytic_lem
  have polynomial_rings_eq_lem_5442 := hL.slice
  have hC := hS.1
  have hT := hS.2.1
  have h_lt_hyp_1882 := hS.2.2.2.1
  obtain ⟨hP, h_step_hyp_20380, hPx⟩ := hPL (l * g) B Y C T q hS
  by_cases coeff_ne_zero_of_val_lem : (C.abs_le_lem_6 t).Nonempty
  swap
  · refine ⟨fun _ => 0, fun O σ _ => differentiableOn_const (0 : ℂ),
      fun x hx => absurd ⟨x, hx⟩ coeff_ne_zero_of_val_lem, ?_⟩
    simp [MatrixLinearNs626.mass_2]
  obtain ⟨x₀, h_mem_hyp_560, h_mem_hyp_2622⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨-, -, h_step_hyp_54132, -, h_log_sum_le_hyp_8⟩ := hPx x₀ h_mem_hyp_560
  set P := IsMvpolyPolyAbsMemPred C T q (l * g) with h_step_hyp_50862
  set S := P.slice (Pi.single 0 (C.p x₀ 0)) with h_step_hyp_43226
  let linear_recurrence_eq_lem_96 : B × (Fin (l * g) → Y) → ℂ := fun z => ∏ j, h (finProdFinEquiv.symm j).2 (z.2 j)
  let f : B × (Fin (l * g) → Y) → ℂ := fun z => if z ∈ S.Ω then linear_recurrence_eq_lem_96 z else 0
  have core_arithmetic_eq_zero_lem_46 : P.ComplexAnalyticNs154 linear_recurrence_eq_lem_96 := by
    intro O σ hσ w hw
    have hO : O ∈ 𝓝 w := hσ.1.mem_nhds hw
    refine DifferentiableAt.differentiableWithinAt ?_
    show DifferentiableAt ℂ (fun w => ∏ j, h (finProdFinEquiv.symm j).2 ((σ w).2 j)) w
    refine CombinatoricsGraphNs500.diff_prod_mem_lem _ fun j _ => ?_
    refine CombinatoricsGraphNs500.diff_eq_of_cont_lem_2 h_coeff_eq_hyp_48 hT (hh _) (ρ := fun w => (σ w).2 j)
      (A := fun w => ![w 0, w j.succ])
      ((continuous_apply j).continuousAt.comp
        (continuous_snd.continuousAt.comp (hσ.2.1.continuousAt hO)))
      (CombinatoricsGraphNs500.diff_eq_lem_50 0 j.succ w) ?_
    filter_upwards [hO] with v core_arithmetic_eq_lem_15176
    obtain ⟨⟨-, h2⟩, h3⟩ := hσ.2.2 v core_arithmetic_eq_lem_15176
    have h_le_hyp_10858 : C.p (σ v).1 0 = v 0 := by simpa [h_step_hyp_50862, IsMvpolyPolyAbsMemPred] using congrFun h3 0
    have h3s : T.p ((σ v).2 j) 1 = v j.succ := by
      simpa [h_step_hyp_50862, IsMvpolyPolyAbsMemPred] using congrFun h3 j.succ
    refine ⟨(h2 j).1, ?_⟩
    funext i
    fin_cases i
    · show T.p ((σ v).2 j) 0 = v 0
      rw [(h_lt_hyp_1882 _ (h2 j).1).2, (h2 j).2, h_le_hyp_10858]
    · exact h3s
  have h_cont_hyp_144 : ContinuousOn linear_recurrence_eq_lem_96 P.Ω := (h_coeff_eq_hyp_48 _ _ P hP).2.2.2.2.2.1 linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have artin_galois_exists_lem_314 : S.ComplexAnalyticNs154 f := by
    intro O σ hσ
    refine (((polynomial_rings_eq_lem_5442 _ _ P hP).2 _ h_step_hyp_54132).2.2.1 linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46 O σ hσ).congr fun w hw => ?_
    have hm : σ w ∈ S.Ω := (hσ.2.2 w hw).1
    simp only [Function.comp_apply, f, if_pos hm]
  have hfm : S.mass_2 (fun z => ‖f z‖ₑ ^ 2) < ⊤ := by
    rw [CombinatoricsGraphNs500.core_arithmetic_eq_lem_23912 S (g' := fun z => ‖linear_recurrence_eq_lem_96 z‖ₑ ^ 2)
      fun z hz => by simp only [f, if_pos hz]]
    rw [h_log_sum_le_hyp_8 (fun z => ‖linear_recurrence_eq_lem_96 z‖ₑ ^ 2) ((ENNReal.continuous_pow 2).comp_continuousOn
      (continuous_enorm.comp_continuousOn h_cont_hyp_144))]
    have hfin : (C.abs_le_lem_6 (C.p x₀)).Finite := hC.2.2.2 _
    have := hfin.to_subtype
    have := Fintype.ofFinite (C.abs_le_lem_6 (C.p x₀))
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun x' _ => ?_
    exact (hAB g l Y (mvpolyPolyAbsDef_26 C T q x'.1) h (H x'.1) (hPx x'.1 x'.2.1).1
      (hbasis x'.1 x'.2.1)).2.1
  have h_mem_hyp_3394 : f ∈ S.matrix_linear_eventually_lem_2 0 := by
    refine ⟨artin_galois_exists_lem_314, fun z hz => by simp only [f, if_neg hz], ?_⟩
    simpa using hfm
  obtain ⟨F, h_mem_hyp_1132, hFf⟩ := h_step_hyp_35208 (l * g) _ P (C.p x₀ 0) hP h_step_hyp_54132 f h_mem_hyp_3394
  obtain ⟨h_step_hyp_8560, -, h_step_hyp_54598⟩ := h_mem_hyp_1132
  have hFc : ContinuousOn F P.Ω := (h_coeff_eq_hyp_48 _ _ P hP).2.2.2.2.2.1 F h_step_hyp_8560
  let wt : B → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
  let m : B → ℝ≥0∞ := fun x =>
    (power_2 (mvpolyPolyAbsDef_26 C T q x) (l * g)).mass_2 fun y => ‖F (x, y)‖ₑ ^ 2
  have h_le_hyp_2570 : ∀ x, wt x ≠ 0 := fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h_ne_hyp_384 : ∀ x, wt x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
  have hk : C.mass_2 (fun x => m x * wt x) < ⊤ := by
    have hG : ContinuousOn (fun z => ‖F z‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) P.Ω := by
      refine CombinatoricsGraphNs500.cont_norm_eq_lem_10 hFc ?_
      have hp : ContinuousOn (fun z => P.p z 0) P.Ω :=
        (continuous_apply 0).comp_continuousOn (h_coeff_eq_hyp_48 _ _ P hP).1
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg (continuousOn_const.mul ?_))
      refine ContinuousOn.log
        (continuousOn_const.add ((continuous_norm.comp_continuousOn hp).pow 2)) ?_
      intro z _
      positivity
    have h1 := h_step_hyp_20380 _ hG
    calc C.mass_2 (fun x => m x * wt x) = P.mass_2 (fun z => ‖F z‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖P.p z 0‖ ^ 2))))) := by
          rw [h1]
          congr 1
          funext x
          rw [← CombinatoricsGraphNs500.combinatorics_graph_eq_lem_4446 _ _ (h_ne_hyp_384 x)]
          congr 1
      _ < ⊤ := h_step_hyp_54598
  have K1 : ∀ x ∈ C.Ω, m x < ⊤ → ∃ val_fld_48 : ℂ, (∀ y : Fin g → Y,
      (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) →
        det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) y = val_fld_48 * CombinatoricsGraphNs500.contMatrixDetDef h y ^ l) ∧
      ENNReal.ofReal (‖val_fld_48‖ ^ 2 * (H x).det.re ^ l) ≤ g.factorial ^ l * m x := by
    intro x hx hm
    obtain ⟨hFs, -, -, h_step_hyp_57534, -⟩ := hPx x hx
    obtain ⟨-, -, h3⟩ := hAB g l Y (mvpolyPolyAbsDef_26 C T q x) h (H x) hFs (hbasis x hx)
    obtain ⟨val_fld_48, h4, h5⟩ := h3 (fun z => F (x, z)) (h_step_hyp_57534 F h_step_hyp_8560) hm
    exact ⟨val_fld_48, h4, h5⟩
  have CardStruct90 : ∀ x ∈ C.Ω, ∀ y y' : Fin g → Y, (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) →
      (∀ j, y' j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) →
      det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) y * CombinatoricsGraphNs500.contMatrixDetDef h y' ^ l =
        det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) y' * CombinatoricsGraphNs500.contMatrixDetDef h y ^ l := by
    intro x hx y y' hy hy'
    obtain ⟨O, σ, hσ, h_eq_hyp_5250, h_step_hyp_32424⟩ := CombinatoricsGraphNs500.combinatorics_graph_exists_lem_422 h_coeff_eq_hyp_48 hC hx
    obtain ⟨polynomialRingsDef_766, h_step_hyp_39422, h_step_hyp_37804, h_step_hyp_28562⟩ := CombinatoricsGraphNs500.cont_eventually_lem_20 h_coeff_eq_hyp_48 hS hσ h_eq_hyp_5250 (y := y)
      fun j => ⟨(hy j).1, (hy j).2.trans h_step_hyp_32424.symm⟩
    obtain ⟨h_step_hyp_16630, h_step_hyp_56238, h_step_hyp_27374, h_step_hyp_23240⟩ := CombinatoricsGraphNs500.cont_eventually_lem_20 h_coeff_eq_hyp_48 hS hσ h_eq_hyp_5250 (y := y')
      fun j => ⟨(hy' j).1, (hy' j).2.trans h_step_hyp_32424.symm⟩
    have e1 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, polynomialRingsDef_766 w j ∈ T.Ω ∧ q (polynomialRingsDef_766 w j) = σ w ∧
        T.p (polynomialRingsDef_766 w j) 1 = T.p (y j) 1 :=
      h_step_hyp_28562.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have h_step_hyp_50370 : ∀ᶠ w in 𝓝 (C.p x), ∀ j, h_step_hyp_16630 w j ∈ T.Ω ∧ q (h_step_hyp_16630 w j) = σ w ∧
        T.p (h_step_hyp_16630 w j) 1 = T.p (y' j) 1 :=
      h_step_hyp_23240.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have d1 := CombinatoricsGraphNs500.combinatorics_graph_prop_of_cont_lem_2 h_coeff_eq_hyp_48 hP h_step_hyp_8560 hσ h_eq_hyp_5250 h_step_hyp_37804 e1
    have h_deriv_hyp_4 := CombinatoricsGraphNs500.combinatorics_graph_prop_of_cont_lem_2 h_coeff_eq_hyp_48 hP h_step_hyp_8560 hσ h_eq_hyp_5250 h_step_hyp_27374 h_step_hyp_50370
    have d2 := CombinatoricsGraphNs500.diff_eq_of_cont_lem_6 h_coeff_eq_hyp_48 hT hh h_step_hyp_37804
      (h_step_hyp_28562.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have h_le_hyp_5908 := CombinatoricsGraphNs500.diff_eq_of_cont_lem_6 h_coeff_eq_hyp_48 hT hh h_step_hyp_27374
      (h_step_hyp_23240.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have hΦ := (d1.mul (h_le_hyp_5908.pow l)).sub (h_deriv_hyp_4.mul (d2.pow l))
    by_contra coeff_ne_zero_of_val_lem
    have h0 : det_sum_eq_of_matrix_lem (l := l) (fun z => F (σ (C.p x), z)) (polynomialRingsDef_766 (C.p x)) *
        CombinatoricsGraphNs500.contMatrixDetDef h (h_step_hyp_16630 (C.p x)) ^ l -
        det_sum_eq_of_matrix_lem (l := l) (fun z => F (σ (C.p x), z)) (h_step_hyp_16630 (C.p x)) *
        CombinatoricsGraphNs500.contMatrixDetDef h (polynomialRingsDef_766 (C.p x)) ^ l ≠ 0 := by
      rw [h_step_hyp_32424, h_step_hyp_39422, h_step_hyp_56238]
      exact sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := hΦ.continuousAt.eventually_ne h0
    have h_eq_hyp_6070 : ∀ᶠ w in 𝓝 (C.p x), ∑' x' : C.abs_le_lem_6 w, m x' * wt x' = ⊤ := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_28562, h_step_hyp_23240, hσ.1.mem_nhds h_eq_hyp_5250] with w hw h1 h2 h3
      obtain ⟨h4, h5⟩ := hσ.2.2 w h3
      have hmem : σ w ∈ C.abs_le_lem_6 w := ⟨h4, h5⟩
      refine eq_top_iff.2 (le_trans ?_ (ENNReal.le_tsum (⟨σ w, hmem⟩ : C.abs_le_lem_6 w)))
      show ⊤ ≤ m (σ w) * wt (σ w)
      by_cases hm : m (σ w) = ⊤
      · rw [hm, ENNReal.top_mul (h_le_hyp_2570 _)]
      · exfalso
        obtain ⟨val_fld_48, h_step_hyp_30254, -⟩ := K1 (σ w) h4 (lt_top_iff_ne_top.2 hm)
        apply hw
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        rw [h_step_hyp_30254 _ fun j => ⟨(h1 j).1, (h1 j).2.1⟩, h_step_hyp_30254 _ fun j => ⟨(h2 j).1, (h2 j).2.1⟩]
        ring
    obtain ⟨V, h_scheme_hyp_2, hVo, hxV⟩ := _root_.mem_nhds_iff.1 h_eq_hyp_6070
    have hpos : 0 < volume V := hVo.measure_pos volume ⟨_, hxV⟩
    have htop : C.mass_2 (fun x => m x * wt x) = ⊤ := by
      refine eq_top_iff.2 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, V.indicator (fun _ => ⊤) w := by
            rw [lintegral_indicator_const hVo.measurableSet, ENNReal.top_mul hpos.ne']
        _ ≤ C.mass_2 (fun x => m x * wt x) := by
            unfold MatrixLinearNs626.mass_2
            refine lintegral_mono fun w => ?_
            by_cases hw : w ∈ V
            · rw [Set.indicator_of_mem hw]
              exact (h_scheme_hyp_2 hw).ge
            · rw [Set.indicator_of_notMem hw]
              exact bot_le
    exact hk.ne htop
  have h_step_hyp_58940 : ∀ x ∈ C.Ω, ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) ∧
      CombinatoricsGraphNs500.contMatrixDetDef h y ≠ 0 := fun x hx =>
    (hAB g l Y (mvpolyPolyAbsDef_26 C T q x) h (H x) (hPx x hx).1 (hbasis x hx)).1
  have h_exists_hyp_34 : ∃ ξ : B → ℂ, ∀ x ∈ C.Ω, ∀ y : Fin g → Y, (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) →
      CombinatoricsGraphNs500.contMatrixDetDef h y ≠ 0 →
        ξ x = det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) y / CombinatoricsGraphNs500.contMatrixDetDef h y ^ l := by
    refine ⟨fun x => if hx : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) ∧
      CombinatoricsGraphNs500.contMatrixDetDef h y ≠ 0 then det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) hx.choose /
        CombinatoricsGraphNs500.contMatrixDetDef h hx.choose ^ l else 0, fun x hx y hy hd => ?_⟩
    have he : ∃ y : Fin g → Y, (∀ j, y j ∈ (mvpolyPolyAbsDef_26 C T q x).Ω) ∧
        CombinatoricsGraphNs500.contMatrixDetDef h y ≠ 0 := ⟨y, hy, hd⟩
    simp only [dif_pos he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    rw [div_eq_div_iff (pow_ne_zero _ h2) (pow_ne_zero _ hd)]
    exact CardStruct90 x hx _ _ h1 hy
  obtain ⟨ξ, hξ⟩ := h_exists_hyp_34
  refine ⟨ξ, ?_, ?_, ?_⟩
  ·
    intro O σ hσ w₀ hw₀
    have hO : O ∈ 𝓝 w₀ := hσ.1.mem_nhds hw₀
    obtain ⟨hx, -⟩ := hσ.2.2 w₀ hw₀
    obtain ⟨y, hy, hd⟩ := h_step_hyp_58940 _ hx
    obtain ⟨polynomialRingsDef_766, h_step_hyp_39422, h_step_hyp_37804, h_step_hyp_28562⟩ := CombinatoricsGraphNs500.cont_eventually_lem_20 h_coeff_eq_hyp_48 hS hσ hw₀ (y := y)
      fun j => ⟨(hy j).1, (hy j).2⟩
    have e1 : ∀ᶠ w in 𝓝 w₀, ∀ j, polynomialRingsDef_766 w j ∈ T.Ω ∧ q (polynomialRingsDef_766 w j) = σ w ∧
        T.p (polynomialRingsDef_766 w j) 1 = T.p (y j) 1 :=
      h_step_hyp_28562.mono fun w hw j => ⟨(hw j).1, (hw j).2.1, by simp [(hw j).2.2]⟩
    have hA := CombinatoricsGraphNs500.combinatorics_graph_prop_of_cont_lem_2 h_coeff_eq_hyp_48 hP h_step_hyp_8560 hσ hw₀ h_step_hyp_37804 e1
    have hD := CombinatoricsGraphNs500.diff_eq_of_cont_lem_6 h_coeff_eq_hyp_48 hT hh h_step_hyp_37804
      (h_step_hyp_28562.mono fun w hw j => ⟨(hw j).1, (hw j).2.2⟩)
    have core_arithmetic_exists_lem_828 : CombinatoricsGraphNs500.contMatrixDetDef h (polynomialRingsDef_766 w₀) ≠ 0 := by rw [h_step_hyp_39422]; exact hd
    have h_discr_eq_hyp_4 : DifferentiableAt ℂ (fun w => CombinatoricsGraphNs500.contMatrixDetDef h (polynomialRingsDef_766 w) ^ l) w₀ :=
      hD.pow l
    have hx0 : CombinatoricsGraphNs500.contMatrixDetDef h (polynomialRingsDef_766 w₀) ^ l ≠ 0 := pow_ne_zero _ core_arithmetic_exists_lem_828
    have hR : DifferentiableAt ℂ (fun w => det_sum_eq_of_matrix_lem (l := l) (fun z => F (σ w, z)) (polynomialRingsDef_766 w) /
        CombinatoricsGraphNs500.contMatrixDetDef h (polynomialRingsDef_766 w) ^ l) w₀ := by
      simp only [div_eq_mul_inv]
      exact hA.mul (h_discr_eq_hyp_4.fun_inv hx0)
    refine (hR.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hO, h_step_hyp_28562, hD.continuousAt.eventually_ne core_arithmetic_exists_lem_828] with w hw h1 h2
    exact hξ _ (hσ.2.2 w hw).1 _ (fun j => ⟨(h1 j).1, (h1 j).2.1⟩) h2
  ·
    intro x hxt
    obtain ⟨hx, hxp⟩ := hxt
    obtain ⟨y, hy, hd⟩ := h_step_hyp_58940 x hx
    rw [hξ x hx y hy hd]
    have hpx : C.p x = C.p x₀ := hxp.trans h_mem_hyp_2622.symm
    have halt : det_sum_eq_of_matrix_lem (l := l) (fun z => F (x, z)) y = CombinatoricsGraphNs500.contMatrixDetDef h y ^ l := by
      rw [← CombinatoricsGraphNs500.combinatorics_graph_prop_lem_398 h y]
      unfold det_sum_eq_of_matrix_lem
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hmem : (x, fun j => y (s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
          ∈ S.Ω := by
        refine ⟨⟨hx, fun j => ⟨(hy _).1, (hy _).2⟩⟩, ?_⟩
        simp [h_step_hyp_50862, IsMvpolyPolyAbsMemPred, hpx]
      beta_reduce
      rw [hFf hmem]
      simp only [f, linear_recurrence_eq_lem_96, if_pos hmem]
    rw [halt, div_self (pow_ne_zero _ hd)]
  ·
    refine lt_of_le_of_lt (CombinatoricsGraphNs500.fin_place_log_sum_exists_lem_2 C
      (g' := fun x => (g.factorial ^ l : ℝ≥0∞) * (m x * wt x)) ?_) ?_
    · intro x hx
      by_cases hm : m x = ⊤
      · rw [hm, ENNReal.top_mul (h_le_hyp_2570 x), ENNReal.mul_top (pow_ne_zero _ (by
          exact_mod_cast (Nat.factorial_pos g).ne'))]
        exact le_top
      · obtain ⟨val_fld_48, h_step_hyp_30254, hb⟩ := K1 x hx (lt_top_iff_ne_top.2 hm)
        obtain ⟨y, hy, hd⟩ := h_step_hyp_58940 x hx
        have he : ξ x = val_fld_48 := by
          rw [hξ x hx y hy hd, h_step_hyp_30254 y hy, mul_div_assoc, div_self (pow_ne_zero _ hd), mul_one]
        rw [he, div_eq_mul_inv, ENNReal.ofReal_mul' (by positivity), ← mul_assoc]
        refine mul_le_mul' hb (le_of_eq ?_)
        have hb1 : 0 < 1 + ‖C.p x 0‖ ^ 2 := by positivity
        show ENNReal.ofReal ((1 + matrixNormSumDef (C.p x)) ^ 2)⁻¹ =
          ENNReal.ofReal (Real.exp (-(2 * Real.log (1 + ‖C.p x 0‖ ^ 2))))
        congr 1
        have hn : matrixNormSumDef (C.p x) = ‖C.p x 0‖ ^ 2 := by simp [matrixNormSumDef]
        rw [hn, Real.exp_neg, show 2 * Real.log (1 + ‖C.p x 0‖ ^ 2) =
          Real.log ((1 + ‖C.p x 0‖ ^ 2) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (by positivity)]
    · rw [CombinatoricsGraphNs500.matrix_linear_eq_lem_2422 C _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
      exact ENNReal.mul_lt_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)).lt_top hk

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
