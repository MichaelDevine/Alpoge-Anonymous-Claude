import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.CoreArithmetic.MatrixLinearNs2372PolynomialRingsMem
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2372DiffProdMem
import Proofs.MatrixLinear.MatrixLinearNs2372LineNormEq92
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMem
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.PolynomialRingsNs2316
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem polynomial_rings_eq_lem_2200 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯) (j : MatrixLinearNs1568 g M) :
    NormStruct20 M 1 (fun τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ j) := by
  simpa [eval_X] using (core_arithmetic_le_lem_1154 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem core_arithmetic_eq_lem_17706 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction (γ⁻¹).1 (arithmeticAction γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := abelian_heights_eq_lem_1568 g
  have hmul : combinatoricsGraphDef_32 (γ⁻¹).1 * combinatoricsGraphDef_32 γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold combinatoricsGraphDef_32
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem polynomial_rings_prop_of_prod_lem_2 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀) {κ : Type} [Fintype κ] (B : MatrixLinearNs1568 g M ⊕ κ → ℕ)
    (U : MatrixLinearNs1568 g M ⊕ κ → ArtinGaloisNs1088 g → ℂ) (hU : ∀ i, NormStruct20 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (val_fld_4958 : ∀ j τ, U (.inl j) τ = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ j) (T : Finset (MatrixLinearNs1568 g M)) (hT : T ∈ 𝒯)
    (x : MatrixLinearNs1568 g M ⊕ κ → ℂ) (hx : x ∈ closure (cone_2 B U (submoduleAbsDef 𝔩 τ₀)))
    (h_step_hyp_16180 : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ cone_2 B U (submoduleAbsDef 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := core_arithmetic_le_lem_1154 g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have h_ne_zero_hyp_318 : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 h_step_hyp_16180
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, h_abs_le_hyp_20⟩ := core_arithmetic_eq_lem_2144 g M 𝒯 hL ε hε
  obtain ⟨xs, h_step_hyp_28826, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ h_step_hyp_34002 using h_step_hyp_28826
  let F : (MatrixLinearNs1568 g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have h_ne_zero_hyp_1302 : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt h_ne_zero_hyp_1302
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, ∃ τ' ∈ K, τ n = arithmeticAction γ.1 τ' := by
    intro n hn
    have artin_galois_le_lem_3434 : (fun j => xs n (.inl j)) = s n • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ n) := by
      funext j
      simp [h_step_hyp_34002 n (.inl j), hB, val_fld_4958]
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i ∈ T, xs n (.inl i) = s n ^ N * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (τ n) := by
      simp only [h_step_hyp_34002, hB, val_fld_4958, pow_one, polynomial_rings_prop_of_mvpoly_poly_lem_412]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (τ n)‖ - ε * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [mvpoly_poly_tot_deg_le_lem_206, artin_galois_le_lem_3434, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact h_abs_le_hyp_20 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  choose γ hγ τ' h_step_hyp_13382 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (ArtinGaloisNs1088 g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', h_step_hyp_35776, φ, hφ, hlim⟩ := hK.tendsto_subseq h_step_hyp_13382
  have h_eq_hyp_2714 := hKs h_step_hyp_35776
  have coreArithmeticDef_1500 : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ (n + N₀)) = c • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (h_step_hyp_13382 n))
  choose c hc h_step_hyp_57366 using coreArithmeticDef_1500
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [h_step_hyp_34002, (hU i).inv (τ' n) (hKs (h_step_hyp_13382 n)) (τ (n + N₀)) (hτ _).1 (c n) (h_step_hyp_57366 n), mul_pow]
    ring
  have h_tendsto_hyp_42 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).artin_galois_prop_lem_1672.continuousOn τ'' h_eq_hyp_2714).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (h_step_hyp_13382 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' h_eq_hyp_2714)
  have hden : Tendsto (fun n => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ' (φ n)) j) atTop (𝓝 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ'' j)) := by
    simpa [val_fld_4958] using h_tendsto_hyp_42 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, val_fld_4958, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ'' j
  have h_step_hyp_43982 : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (h_tendsto_hyp_42 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := h_ne_zero_hyp_318
    exact h_step_hyp_16180 (Finset.prod_eq_zero hi (by rw [h_step_hyp_43982, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, core_arithmetic_eq_lem_17706 _ (hKs (h_step_hyp_13382 n))]⟩
  have polynomial_rings_eq_lem_148 : τ'' ∈ closure (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, h_step_hyp_12360⟩ := ((core_arithmetic_eq_lem_12172 g 𝔩 τ₀ hN).2 (artin_galois_exists_of_submodule_lem g M)).1 τ'' h_eq_hyp_2714 polynomial_rings_eq_lem_148
  obtain ⟨d, hd, h_step_hyp_61684⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [h_step_hyp_43982 i, h_step_hyp_12360, (hU i).inv ρ hρ.1 (arithmeticAction δ.1 ρ) (h_step_hyp_12360 ▸ h_eq_hyp_2714) d h_step_hyp_61684, mul_pow, mul_assoc]

private theorem deriv_eventually_lem_18 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hL : ConvexMeasureCellNs8 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀) {κ : Type} [Fintype κ] (B : MatrixLinearNs1568 g M ⊕ κ → ℕ)
    (U : MatrixLinearNs1568 g M ⊕ κ → ArtinGaloisNs1088 g → ℂ) (hU : ∀ i, NormStruct20 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (val_fld_4958 : ∀ j τ, U (.inl j) τ = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ j) (x : MatrixLinearNs1568 g M ⊕ κ → ℂ)
    (hx : x ∈ cone_2 B U (submoduleAbsDef 𝔩 τ₀)) :
    ∃ (Φ : (Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) → MatrixLinearNs1568 g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ cone_2 B U (submoduleAbsDef 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, h_step_hyp_61810⟩ := hx
  obtain ⟨-, val_fld_5750, -⟩ := matrix_linear_mem_lem_1424 g 𝔩 τ₀ hN
  obtain ⟨h_lt_hyp_1890, hws, h_finrank_le_hyp_74⟩ := val_fld_5750 τ hτ
  have h_step_hyp_260 := matrix_linear_eq_lem_1338 g 𝔩 τ h_lt_hyp_1890
  rw [hws, h_finrank_le_hyp_74] at h_step_hyp_260
  obtain ⟨D, Φ, hC⟩ := h_step_hyp_260
  obtain ⟨h_step_hyp_59684, hinj⟩ := matrix_linear_eq_lem_8398 g M 𝒯 hL (submoduleAbsDef 𝔩 τ₀) τ (finrankDef_12 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) → MatrixLinearNs1568 g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have h_mem_hyp_3948 : ∀ w ∈ Metric.ball (0 : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (h_step_hyp_59684 (U i) (hU i).artin_galois_prop_lem_1672).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, h_step_hyp_61810, Pi.zero_apply, add_zero]
  · let π : (MatrixLinearNs1568 g M ⊕ κ → ℂ) →L[ℂ] (MatrixLinearNs1568 g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (finrankDef_12 𝔩 τ₀ + 1) → ℂ => (s + w 0) • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, val_fld_4958, smul_eq_mul]
    have h_eq_hyp_3550 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 h_eq_hyp_3550).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, h_mem_hyp_3948 w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.IsAbsExistsPred156]
    exact ⟨_, htail w hw, rfl⟩

theorem polynomial_rings_eq_lem_6922 (hF : MvpolyPolyIdealStruct116) : IsDiffAbsExistsPred := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, h_step_hyp_16180⟩
  set B : MatrixLinearNs1568 g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : MatrixLinearNs1568 g M ⊕ κ → ArtinGaloisNs1088 g → ℂ := Sum.elim (fun i τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) u
  have hU : ∀ i, NormStruct20 M (B i) (U i) := by
    rintro (j | i)
    exacts [polynomial_rings_eq_lem_2200 hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have val_fld_4958 : ∀ j τ, U (.inl j) τ = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ j := fun _ _ => rfl
  have h_step_hyp_17852 := matrix_linear_eq_lem_6440 g M 𝒯 hL 𝔩 τ₀ hN (MatrixLinearNs1568 g M ⊕ κ) B U hU
  have hh : ∀ y : MatrixLinearNs1568 g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (MatrixLinearNs1568 g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (finrankDef_12 𝔩 τ₀ + 1) (cone_2 B U (submoduleAbsDef 𝔩 τ₀)) h_step_hyp_17852.1 rfl
    h_step_hyp_17852.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact polynomial_rings_prop_of_prod_lem_2 hL hN B U hU hB val_fld_4958 T hT y hy hyT
  · intro y hy _
    exact deriv_eventually_lem_18 hL hN B U hU hB val_fld_4958 y hy

end MatrixLinearNs2372.PolynomialRingsNs2316
