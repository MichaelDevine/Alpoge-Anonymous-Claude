import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core
open Hyperbolic (Space2 matrixNormSumDef)

variable {X X' : Type} {n : ℕ}

private lemma fin_place_log_sum_exists_lem_2 (U : MatrixLinearNs626 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass_2 g ≤ U.mass_2 g' := by
  unfold MatrixLinearNs626.mass_2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma log_norm_eq_lem_2 {U : MatrixLinearNs626 X n} {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.MatrixLinearNs220 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma sum_mem_lem_28 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.MatrixLinearNs220 (B i)) : U.MatrixLinearNs220 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact matrix_linear_le_lem_250 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma matrix_linear_prop_lem_682 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (h : U.MatrixLinearNs220 B)
    (k : ℕ) : U.MatrixLinearNs220 ((k : ℝ) • B) := by
  have := sum_mem_lem_28 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma matrix_linear_prop_lem_1350 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (h : U.MatrixLinearNs220 B) :
    U.MatrixLinearNs48 B :=
  ⟨B, 0, h, (l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma matrix_linear_prop_lem_1384 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hφ : U.MatrixLinearNs48 φ)
    (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', matrix_linear_le_lem_250 _ _ hB hC, matrix_linear_le_lem_250 _ _ hB' hC', by abel⟩

private lemma matrix_linear_prop_lem_44 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ} (hφ : U.MatrixLinearNs48 φ)
    (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, matrix_linear_le_lem_250 _ _ hB hC', matrix_linear_le_lem_250 _ _ hB' hC, by abel⟩

private lemma matrix_linear_prop_lem_1774 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (h : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_prop_lem_1728 {n' : ℕ} {U : MatrixLinearNs626 X n} {U' : MatrixLinearNs626 X n'} (h_supp_mem_hyp_54 : ∀ B, U.MatrixLinearNs220 B → U'.MatrixLinearNs220 B) {φ : X → ℝ}
    (h : U.MatrixLinearNs48 φ) : U'.MatrixLinearNs48 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', h_supp_mem_hyp_54 B hB, h_supp_mem_hyp_54 B' hB', rfl⟩

private lemma matrix_linear_prop_lem_1812 {U U' : MatrixLinearNs626 X n} (h_step_hyp_61992 : U'.Ω ⊆ U.Ω) (absDef_164 : ∀ f, U.MatrixLinearNs1264 f → U'.MatrixLinearNs1264 f)
    {B : X → ℝ} (h : U.MatrixLinearNs220 B) : U'.MatrixLinearNs220 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => absDef_164 _ (hW i), fun x hx => hpos x (h_step_hyp_61992 hx)⟩


private lemma log_exp_eq_of_cont_lem (l : CoreArithmeticNs134) {e : ℕ} {U V : MatrixLinearNs626 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.IsMatrixLinearEqPred1430) (hUV : U.IsCoeffEqZeroPred6 V J) (hπ : U.AbelianHeightsNs8 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (h_sum_hyp_258 : U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (h_step_hyp_27092 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).mass_2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, h_step_hyp_44042, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_24384, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [h_step_hyp_44042 _ hg]
  calc (U.pull π).mass_2 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).mass_2 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine fin_place_log_sum_exists_lem_2 _ fun z hz => ?_
        by_cases matrix_eq_zero_lem_168 : J (π z) = 0
        · simp [matrix_eq_zero_lem_168]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 matrix_eq_zero_lem_168) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [h_step_hyp_27092 z hz])
    _ = U.mass_2 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := h_step_hyp_24384 _
    _ ≤ U.mass_2 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine fin_place_log_sum_exists_lem_2 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.mass_2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold MatrixLinearNs626.mass_2
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) h_sum_hyp_258


private lemma mvpoly_poly_abs_eq_zero_lem_2 {D : MvPolynomial (Fin 1) ℂ} (hD : D ≠ 0) :
    {t : ℂ | MvPolynomial.eval (fun _ => t) D = 0}.Finite := by
  set D' : Polynomial ℂ := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ)) D with hD'
  have hcomp : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℂ))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Subsingleton.elim i 0]
  have hinv : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) D' = D := by
    rw [hD', ← AlgHom.comp_apply, hcomp, AlgHom.id_apply]
  have h_step_hyp_608 : D' ≠ 0 := by
    intro h0
    apply hD
    rw [← hinv, h0, map_zero]
  refine (Polynomial.finite_setOfPred_isRoot h_step_hyp_608).subset fun t ht => ?_
  have heval : Polynomial.eval t D' = MvPolynomial.eval (fun _ => t) D := by
    rw [hD', ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      ← MvPolynomial.coe_aeval_eq_eval]
    simp
  show Polynomial.IsRoot D' t
  rw [Polynomial.IsRoot.def, heval]
  exact ht

private lemma mvpoly_poly_ne_zero_lem_98 (l : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMatrixLinearEqPred1430) {h : X → ℂ}
    (hh : U.MatrixLinearNs1264 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 ∧
      ∀ x ∈ U.Ω, h x = 0 → MvPolynomial.eval (U.p x) Q = 0 := by
  obtain ⟨-, -, -, hnorm, -⟩ := l.matrix_linear_prop_of_norm_lem_16 n X U hU.1
  obtain ⟨a, P, hP⟩ := hnorm h hh
  have hQ : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → MvPolynomial.eval ξ (P.coeff 0) =
      ∏ i ∈ (hU.1.2.2.2 ξ).toFinset, (0 - MvPolynomial.eval ξ U.Δ ^ a * h i) := by
    intro ξ hξ
    rw [← Polynomial.eval₂_at_zero, hP ξ hξ 0, finprod_mem_eq_finite_toFinset_prod _ (hU.1.2.2.2 ξ)]
  refine ⟨P.coeff 0, fun h_ne_zero_hyp_604 => ?_, fun x hx hx0 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, coreArithmeticDef_2274, -⟩ := l.deriv_sum_eq_of_analytic_lem n X U hU.1
    have h_step_hyp_34084 := (coreArithmeticDef_2274 hU.2.isPreconnected h hh.1 h0).2
    obtain ⟨x₀, hx₀, -⟩ := h0
    have hopen : IsOpen {ξ : Space2 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
    have hpos := hopen.measure_pos volume ⟨U.p x₀, hU.1.2.1 x₀ hx₀⟩
    obtain ⟨ξ, hξ, h_mem_hyp_1574⟩ : ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ξ ∉ U.p '' {x ∈ U.Ω | h x = 0} := by
      by_contra hc
      refine hpos.ne' (measure_mono_null (fun ξ hξ => ?_) h_step_hyp_34084)
      by_contra h_mem_hyp_1574
      exact hc ⟨ξ, hξ, h_mem_hyp_1574⟩
    have h1 := hQ ξ hξ
    rw [h_ne_zero_hyp_604, map_zero, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨x, hx, hx0⟩ := h1
    rw [Set.Finite.mem_toFinset] at hx
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at hx0
    rcases hx0 with hx0 | hx0
    · exact pow_ne_zero a hξ hx0
    · exact h_mem_hyp_1574 ⟨x, ⟨hx.1, hx0⟩, hx.2⟩
  · have hξ := hU.1.2.1 x hx
    rw [hQ _ hξ]
    refine Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨hx, rfl⟩) ?_
    rw [hx0, mul_zero, sub_zero]

private lemma matrix_linear_exists_lem_1082 (l : CoreArithmeticNs134) {U V : MatrixLinearNs626 X n} {J : X → ℂ} (hU : U.IsMatrixLinearEqPred1430)
    (hUV : U.IsCoeffEqZeroPred6 V J) {h : X → ℂ} (hh : U.MatrixLinearNs1264 h) (h0 : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ V.Ω, h x ≠ 0 := by
  obtain ⟨-, ⟨v, core_arithmetic_eq_lem_15176⟩, ⟨g, hg, h_subset_hyp_188, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, coreArithmeticDef_2274, -⟩ := l.deriv_sum_eq_of_analytic_lem n X U hU.1
  have polynomial_rings_eq_lem_148 := (coreArithmeticDef_2274 hU.2.isPreconnected h hh.1 h0).1
  rw [h_subset_hyp_188] at core_arithmetic_eq_lem_15176 ⊢
  obtain ⟨W, h_eq_hyp_8942, h_step_hyp_38784⟩ := continuousOn_iff'.1 (hcont g hg.1) {0}ᶜ isOpen_compl_singleton
  have h_step_hyp_192 : v ∈ W ∩ U.Ω := by
    rw [← h_step_hyp_38784]
    exact ⟨core_arithmetic_eq_lem_15176.2, core_arithmetic_eq_lem_15176.1⟩
  obtain ⟨x, hxW, hxU, hx⟩ := mem_closure_iff.1 (polynomial_rings_eq_lem_148 core_arithmetic_eq_lem_15176.1) W h_eq_hyp_8942 h_step_hyp_192.1
  have hxg : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := by
    rw [h_step_hyp_38784]
    exact ⟨hxW, hxU⟩
  exact ⟨x, ⟨hxU, hxg.1⟩, hx⟩

private lemma mvpoly_poly_abs_eventually_lem_2 (l : CoreArithmeticNs134) {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}.Finite := by
  let E : MatrixLinearNs626 (Space2 (n + 1)) (n + 1) := ⟨∅, id, Q⟩
  have hE : E.IsMvpolyPolyAbsNeZeroPred2 := ⟨hQ, fun x hx => hx.elim, IsCoveringMapOn.of_isEmpty _ _,
    fun ξ => Set.finite_empty.subset inter_subset_left⟩
  filter_upwards [(l.line n).2.2.2.2.2 _ E hE] with L hL
  refine (mvpoly_poly_abs_eq_zero_lem_2 hL.1.1).subset fun t ht => ?_
  show MvPolynomial.eval (fun _ => t) (MvPolynomial.aeval
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q) = 0
  have key := MvPolynomial.aeval_bind₁ (fun _ : Fin 1 => t)
    (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) Q
  rw [← MvPolynomial.aeval_eq_bind₁] at key
  erw [key]
  show MvPolynomial.eval (fun i => (MvPolynomial.aeval (fun _ : Fin 1 => t))
    (MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0)) Q = 0
  have ht' : MvPolynomial.eval (L.1 + t • L.2) Q = 0 := ht
  convert ht' using 3
  funext i
  simp [mul_comm]

theorem matrix_linear_eq_lem_11820 : IsMatrixLinearEqPred614 := by
  intro l c E matrix_linear_eq_lem_6526 al artin_galois_eq_lem_276 n X _ A U V J κ θ hU hκ hθ h_sum_eq_zero_hyp h_sum_hyp_258 hUV η hη
  have hUs : U.IsMvpolyPolyAbsNeZeroPred2 := hU.1
  have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_hyp_61992, -⟩ := hUV.2.2.1
    rw [h_step_hyp_61992]
    exact fun x hx => hx.1
  have h_step_hyp_56300 : V.MatrixLinearNs1264 J := hUV.2.2.2.2.1
  have h_lt_hyp_1466 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨hV, -, h_step_hyp_7674, hcov⟩ := l.change (n + 1) X U V J hU hUV
  have hUp : ∀ i, U.MatrixLinearNs1264 fun x => U.p x i := fun i => by
    simpa using (l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs).1 (MvPolynomial.X i)
  obtain ⟨m, hm, h_le_hyp_3248⟩ : ∃ m : ℝ, 0 < m ∧ 2 * V.IsAbsEventuallyPred14 θ / m ≤ η := by
    refine ⟨2 * |V.IsAbsEventuallyPred14 θ| / η + 1, add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos, ?_⟩
    rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hη.le) one_pos)]
    have h1 : 2 * |V.IsAbsEventuallyPred14 θ| / η * η = 2 * |V.IsAbsEventuallyPred14 θ| := div_mul_cancel₀ _ hη.ne'
    nlinarith [le_abs_self (V.IsAbsEventuallyPred14 θ)]
  obtain ⟨h, h_step_hyp_9368, infPlaceFinPlaceDiscrDef, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_sum_eq_zero_hyp
  obtain ⟨Q, h_ne_zero_hyp_604, hQ⟩ := mvpoly_poly_ne_zero_lem_98 l hV (hUV.2.2.2.1 h h_step_hyp_9368)
    (matrix_linear_exists_lem_1082 l hU hUV h_step_hyp_9368 infPlaceFinPlaceDiscrDef)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12 m] with j hj
  obtain ⟨-, h_eq_hyp_5124, -⟩ := matrix_linear_eq_lem_6526 X A j
  set π := A.proj j
  set e := (A.N j).index
  have hπ : U.AbelianHeightsNs8 π e := h_eq_hyp_5124 (n + 1) U
  obtain ⟨h_step_hyp_40604, -, h_step_hyp_23704, -, -⟩ := hcov (A.CoreArithmeticNs172 j) π e hπ
  obtain ⟨h_step_hyp_34890, -, -, h_step_hyp_48222, h_step_hyp_28380, -, -, -, -, -⟩ := l.cover (n + 1) X (A.CoreArithmeticNs172 j) U π e hUs hπ
  obtain ⟨hWs, -, -, h_step_hyp_26422, -, -, -, -, -, -⟩ := l.cover (n + 1) X (A.CoreArithmeticNs172 j) V π e hVs h_step_hyp_40604
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  have h_step_hyp_5522 : ∀ φ, U.MatrixLinearNs48 φ → (V.pull π).MatrixLinearNs48 (φ ∘ π) := by
    intro φ hφ
    obtain ⟨B, B', hB, hB', h_step_hyp_826⟩ := hφ
    refine ⟨B ∘ π, B' ∘ π, matrix_linear_prop_lem_1812 hWU h_step_hyp_23704 (h_step_hyp_28380 B hB),
      matrix_linear_prop_lem_1812 hWU h_step_hyp_23704 (h_step_hyp_28380 B' hB'), ?_⟩
    rw [h_step_hyp_826]
    rfl
  have h_eq_hyp_9516 : (V.pull π).MatrixLinearNs48 (κ ∘ π) := h_step_hyp_5522 κ hκ
  have h_supp_subset_hyp_26 : (V.pull π).MatrixLinearNs48 (θ ∘ π) := h_step_hyp_5522 θ hθ
  have h_eq_hyp_9132 : (V.pull π).MatrixLinearNs220 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    log_norm_eq_lem_2 (h_step_hyp_26422 J h_step_hyp_56300) fun z hz => h_lt_hyp_1466 _ hz
  have h_log_norm_eq_hyp_2 : (V.pull π).ConvexMeasureAlgebraNs fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m := by
    have h1 := matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_44 l hWs h_eq_hyp_9516 (matrix_linear_prop_lem_1350 l hWs h_eq_hyp_9132))
    have h2 := Submodule.smul_mem _ (1 / m) (matrix_linear_prop_lem_1774 h_supp_subset_hyp_26)
    have heq : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) =
        (κ ∘ π - fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) - (1 / m) • (θ ∘ π) := by
      funext z
      simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.sub_mem _ h1 h2
  have h_cont_hyp_138 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ (π z) / m) (V.pull π).Ω :=
    ((l.matrix_linear_prop_of_norm_lem_16 (n + 1) _ (V.pull π) hWs).2.2.2.2.2.2.2.2 _ h_log_norm_eq_hyp_2).1
  have h_eq_hyp_1744 := log_exp_eq_of_cont_lem l hU hUV hπ (h_sum_hyp_258 (1 / m) (one_div_pos.2 hm))
    (θ' := fun z => θ (π z) / m) (fun z _ => (one_div_mul_eq_div m (θ (π z))).le) h_cont_hyp_138
  have h_step_hyp_13486 : V.ConvexMeasureAlgebraNs κ := h_step_hyp_7674 κ (matrix_linear_prop_lem_1774 hκ)
  have h_mem_hyp_2764 : V.ConvexMeasureAlgebraNs θ := h_step_hyp_7674 θ (matrix_linear_prop_lem_1774 hθ)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 _ (V.pull π) hWs,
    ((E.val_fld_5310 n X V hVs).1 κ h_step_hyp_13486).1, ((E.val_fld_5310 n X V hVs).1 θ h_mem_hyp_2764).1,
    c.val_fld_3030 n _ (V.pull π) _ hWs h_cont_hyp_138 h_eq_hyp_1744, mvpoly_poly_abs_eventually_lem_2 l h_ne_zero_hyp_604]
    with L h_step_hyp_53104 coreArithmeticDef_2040 h_le_hyp_12952 h_le_hyp_10174 h_eq_hyp_9294 h_finrank_hyp_62
  obtain ⟨h_step_hyp_61410, h_step_hyp_48324, -, -, -, h_step_hyp_46024, -, -⟩ := h_step_hyp_53104
  obtain ⟨hCs, -, -, h_step_hyp_200, h_step_hyp_55292, -, -, -⟩ := coreArithmeticDef_2040
  have hC : (V.pull π).poly_eq_lem_2 L = (V.poly_eq_lem_2 L).pull π := rfl
  have h_eq_hyp_2034 : (V.poly_eq_lem_2 L).AbelianHeightsNs8 π e := ⟨fun x hx => h_step_hyp_40604.1 x hx.1, fun x hx => h_step_hyp_40604.2 x hx.1⟩
  obtain ⟨-, h_step_hyp_45570, -, -, -, h_step_hyp_14746, -, -, -, -⟩ := l.cover 1 X _ (V.poly_eq_lem_2 L) π e h_step_hyp_61410 h_eq_hyp_2034
  obtain ⟨-, -, -, -, h_step_hyp_20078⟩ := l.degree X (V.poly_eq_lem_2 L) h_step_hyp_61410
  obtain ⟨-, h_eq_hyp_1008, h_step_hyp_12770, -, h_step_hyp_48738⟩ := l.degree _ ((V.pull π).poly_eq_lem_2 L) hCs
  obtain ⟨-, -, -, -, -, -, h_step_hyp_15734, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 1 _ ((V.pull π).poly_eq_lem_2 L) hCs
  set C := (V.pull π).poly_eq_lem_2 L
  have h_step_hyp_8326 : C.ConvexMeasureAlgebraNs (κ ∘ π) := by rw [hC]; exact h_step_hyp_14746 κ (h_step_hyp_46024 κ h_step_hyp_13486)
  have h_card_le_hyp_314 : C.ConvexMeasureAlgebraNs (θ ∘ π) := by rw [hC]; exact h_step_hyp_14746 θ (h_step_hyp_46024 θ h_mem_hyp_2764)
  have hJC : C.MatrixLinearNs220 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := h_step_hyp_55292 _ h_eq_hyp_9132
  have h_step_hyp_1228 : C.MatrixLinearNs48 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    matrix_linear_prop_lem_1384 l hCs (matrix_linear_prop_lem_44 l hCs (matrix_linear_prop_lem_1728 h_step_hyp_55292 h_eq_hyp_9516)
      (matrix_linear_prop_lem_1350 l hCs hJC)) (matrix_linear_prop_lem_1350 l hCs (matrix_linear_prop_lem_682 l hCs h_step_hyp_15734 n))
  have h_step_hyp_15628 : C.degree_2 (κ ∘ π) = e * V.IsAbsEventuallyPred14 κ := by
    rw [hC, (h_step_hyp_20078 κ (h_step_hyp_46024 κ h_step_hyp_13486)).2.2.2 _ π e h_eq_hyp_2034, h_le_hyp_12952]
  have h_step_hyp_40730 : C.degree_2 (θ ∘ π) = e * V.IsAbsEventuallyPred14 θ := by
    rw [hC, (h_step_hyp_20078 θ (h_step_hyp_46024 θ h_mem_hyp_2764)).2.2.2 _ π e h_eq_hyp_2034, h_le_hyp_10174]
  have h_deg_lt_hyp_4 : C.degree_2 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    h_step_hyp_12770 (J ∘ π) (h_step_hyp_200 _ (h_step_hyp_26422 J h_step_hyp_56300)) fun z hz => h_lt_hyp_1466 _ hz.1
  have h_step_hyp_8860 : C.degree_2 C.α = e * V.deg_ne_lem := by
    rw [h_eq_hyp_1008, hC, h_step_hyp_45570, h_step_hyp_48324]
    push_cast
    ring
  have hJt : C.ConvexMeasureAlgebraNs fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs hJC)
  have hαt : C.ConvexMeasureAlgebraNs ((n : ℝ) • C.α) :=
    matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs (matrix_linear_prop_lem_682 l hCs h_step_hyp_15734 n))
  have h_step_hyp_8574 : C.degree_2 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.IsAbsEventuallyPred14 κ + e * n * V.deg_ne_lem := by
    have h1 := ((h_step_hyp_48738 _ (Submodule.sub_mem _ h_step_hyp_8326 hJt)).2.2.1 _ hJt).1
    have h2 := ((h_step_hyp_48738 _ (Submodule.sub_mem _ h_step_hyp_8326 hJt)).2.2.1 _ hαt).1
    have h3 := (h_step_hyp_48738 _ (matrix_linear_prop_lem_1774 (matrix_linear_prop_lem_1350 l hCs h_step_hyp_15734))).2.1 n
    rw [sub_add_cancel, h_step_hyp_15628, h_deg_lt_hyp_4] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, h_step_hyp_8860]
    linarith
  have h_step_hyp_44144 : ∀ σ a, C.IsMvpolyPolyCoeffEqZeroPred2 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) → IsLogNormAbsEventuallyPred σ (θ ∘ π) a →
      a = 0 ∨ a ≤ -m := by
    intro σ a hσ h_eq_hyp_7724 h_step_hyp_40506
    have h_step_hyp_23708 : (U.pull π).IsMvpolyPolyCoeffEqZeroPred2 σ := by
      refine ⟨hσ.1.mono fun s hs => ⟨hs.1, hWU hs.2.1⟩, fun i => ?_⟩
      have h_step_hyp_45152 : C.MatrixLinearNs1264 fun z => U.p (π z) i := h_step_hyp_200 _ (h_step_hyp_23704 _ (h_step_hyp_48222 _ (hUp i)))
      exact ((al 1 _ C hCs).1 σ hσ).1 _ h_step_hyp_45152
    refine hj σ a h_step_hyp_23708 ?_ h_step_hyp_40506
    by_contra hc
    rw [Filter.not_frequently] at hc
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        C.p (σ s) 0 ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0} := by
      filter_upwards [hc, hσ.1] with s hs hs'
      have hz := hs'.2
      have h0 := hQ (π (σ s)) hz.1 (not_not.1 hs)
      have hp : V.p (π (σ s)) = L.1 + C.p (σ s) 0 • L.2 := hz.2
      rw [hp] at h0
      exact h0
    have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        ∀ t ∈ {t : ℂ | MvPolynomial.eval (L.1 + t • L.2) Q = 0}, C.p (σ s) 0 ≠ t :=
      (Filter.eventually_all_finite h_finrank_hyp_62).2 fun t _ =>
        (h_eq_hyp_7724 fun _ => t).mono fun s hs ht => hs (funext fun _ => ht)
    obtain ⟨s, hs1, det_eq_lem_132⟩ := (h1.and h2).exists
    exact det_eq_lem_132 _ hs1 rfl
  have h_step_hyp_43760 : C.mass_2 (fun x => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) x - (θ ∘ π) x / m))) < ⊤ := by
    convert h_eq_hyp_9294 using 4 with z
    simp only [Function.comp_apply]
    ring_nf
  have hadj := artin_galois_eq_lem_276 _ C _ (θ ∘ π) m hCs h_step_hyp_1228 h_card_le_hyp_314 hm h_step_hyp_44144 h_step_hyp_43760
  rw [h_step_hyp_8574, h_step_hyp_40730] at hadj
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h_eq_hyp_322 : (e : ℝ) * (2 * V.IsAbsEventuallyPred14 θ / m) ≤ e * η := mul_le_mul_of_nonneg_left h_le_hyp_3248 he
  have hsplit : 2 * (e * V.IsAbsEventuallyPred14 θ) / m = (e : ℝ) * (2 * V.IsAbsEventuallyPred14 θ / m) := by ring
  rw [hsplit] at hadj
  nlinarith

end Arithmetic2.MilnorWood.Core
