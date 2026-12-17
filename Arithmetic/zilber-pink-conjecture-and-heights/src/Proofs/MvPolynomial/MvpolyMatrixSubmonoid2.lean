import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceFinrank3
import Proofs.Matrix.MatrixCompactFinsetMem
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Matrix.MatrixDetLinearMapMem
import Proofs.Convex.ConvexMvpolyPoly3
import Proofs.Matrix.MatrixComplexDerivMem
import Proofs.Matrix.MatrixSubgroupComplexEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.MvpolyMatrixNs56
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem of_finset_lem_118 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hL : AuxNs5727 g M 𝒯) (j : aux_sym_6119 g M) :
    ComplexNormStruct2 M 1 (fun τ => aux_sym_9136 M τ j) := by
  simpa [eval_X] using (aux_lem_5356 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem aux_eq_lem_11418 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 (γ⁻¹).1 (aux_sym_47 γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := aux_lem_15994 g
  have hmul : aux_sym_345 (γ⁻¹).1 * aux_sym_345 γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold aux_sym_345
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem aux_mem_lem_148 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hL : AuxNs5727 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ₀) {κ : Type} [Fintype κ] (B : aux_sym_6119 g M ⊕ κ → ℕ)
    (U : aux_sym_6119 g M ⊕ κ → aux_sym_3628 g → ℂ) (hU : ∀ i, ComplexNormStruct2 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (aux_sym_8118 : ∀ j τ, U (.inl j) τ = aux_sym_9136 M τ j) (T : Finset (aux_sym_6119 g M)) (hT : T ∈ 𝒯)
    (x : aux_sym_6119 g M ⊕ κ → ℂ) (hx : x ∈ closure (aux_decl_194 B U (aux_sym_179 𝔩 τ₀)))
    (h_step_14262 : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ aux_decl_194 B U (aux_sym_179 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := aux_lem_5356 g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have h_step_9666 : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 h_step_14262
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, h_step_2236⟩ := aux_lem_2930 g M 𝒯 hL ε hε
  obtain ⟨xs, h_step_25464, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ h_step_29962 using h_step_25464
  let F : (aux_sym_6119 g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have h_step_36299 : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have aux_sym_398 : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt h_step_36299
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ aux_sym_472 g M, ∃ τ' ∈ K, τ n = aux_sym_47 γ.1 τ' := by
    intro n hn
    have aux_sym_10077 : (fun j => xs n (.inl j)) = s n • aux_sym_9136 M (τ n) := by
      funext j
      simp [h_step_29962 n (.inl j), hB, aux_sym_8118]
    have aux_sym_8200 : ∏ i ∈ T, xs n (.inl i) = s n ^ N * aux_sym_4076 M T (τ n) := by
      simp only [h_step_29962, hB, aux_sym_8118, pow_one, aux_sym_4076]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖aux_sym_4076 M T (τ n)‖ - ε * ‖aux_sym_9136 M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [aux_sym_8200, aux_sym_10077, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact h_step_2236 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 aux_sym_398
  choose γ hγ τ' h_step_11797 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (aux_sym_3628 g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', h_step_31554, φ, hφ, hlim⟩ := hK.tendsto_subseq h_step_11797
  have h_step_15629 := hKs h_step_31554
  have aux_sym_5649 : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ aux_sym_9136 M (τ (n + N₀)) = c • aux_sym_9136 M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (h_step_11797 n))
  choose c hc h_step_50778 using aux_sym_5649
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [h_step_29962, (hU i).inv (τ' n) (hKs (h_step_11797 n)) (τ (n + N₀)) (hτ _).1 (c n) (h_step_50778 n), mul_pow]
    ring
  have h_step_19228 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).aux_sym_5811.continuousOn τ'' h_step_15629).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (h_step_11797 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' h_step_15629)
  have hden : Tendsto (fun n => aux_sym_9136 M (τ' (φ n)) j) atTop (𝓝 (aux_sym_9136 M τ'' j)) := by
    simpa [aux_sym_8118] using h_step_19228 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / aux_sym_9136 M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / aux_sym_9136 M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, aux_sym_8118, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / aux_sym_9136 M τ'' j
  have h_step_38859 : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (h_step_19228 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := h_step_9666
    exact h_step_14262 (Finset.prod_eq_zero hi (by rw [h_step_38859, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, aux_eq_lem_11418 _ (hKs (h_step_11797 n))]⟩
  have aux_sym_446 : τ'' ∈ closure (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, h_step_10896⟩ := ((aux_lem_15775 g 𝔩 τ₀ hN).2 (aux_sym_472 g M)).1 τ'' h_step_15629 aux_sym_446
  obtain ⟨d, hd, h_step_54582⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [h_step_38859 i, h_step_10896, (hU i).inv ρ hρ.1 (aux_sym_47 δ.1 ρ) (h_step_10896 ▸ h_step_15629) d h_step_54582, mul_pow, mul_assoc]

private theorem complex_deriv_lem_162 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hL : AuxNs5727 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ₀) {κ : Type} [Fintype κ] (B : aux_sym_6119 g M ⊕ κ → ℕ)
    (U : aux_sym_6119 g M ⊕ κ → aux_sym_3628 g → ℂ) (hU : ∀ i, ComplexNormStruct2 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (aux_sym_8118 : ∀ j τ, U (.inl j) τ = aux_sym_9136 M τ j) (x : aux_sym_6119 g M ⊕ κ → ℂ)
    (hx : x ∈ aux_decl_194 B U (aux_sym_179 𝔩 τ₀)) :
    ∃ (Φ : (Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) → aux_sym_6119 g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ aux_decl_194 B U (aux_sym_179 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, h_step_54702⟩ := hx
  obtain ⟨-, aux_sym_9456, -⟩ := aux_lem_17283 g 𝔩 τ₀ hN
  obtain ⟨h_step_45768, hws, h_step_23904⟩ := aux_sym_9456 τ hτ
  have h_step_206 := aux_lem_3222 g 𝔩 τ h_step_45768
  rw [hws, h_step_23904] at h_step_206
  obtain ⟨D, Φ, hC⟩ := h_step_206
  obtain ⟨h_step_52819, hinj⟩ := aux_lem_19792 g M 𝒯 hL (aux_sym_179 𝔩 τ₀) τ (aux_sym_5355 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) → aux_sym_6119 g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have h_step_50883 : ∀ w ∈ Metric.ball (0 : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (h_step_52819 (U i) (hU i).aux_sym_5811).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, h_step_54702, Pi.zero_apply, add_zero]
  · let π : (aux_sym_6119 g M ⊕ κ → ℂ) →L[ℂ] (aux_sym_6119 g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (aux_sym_5355 𝔩 τ₀ + 1) → ℂ => (s + w 0) • aux_sym_9136 M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, aux_sym_8118, smul_eq_mul]
    have h_step_20187 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 h_step_20187).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, h_step_50883 w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.aux_sym_4418]
    exact ⟨_, htail w hw, rfl⟩

theorem aux_lem_31091 (hF : mvpolyIdealComplexDef_48) : auxDef_10560 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, h_step_14262⟩
  set B : aux_sym_6119 g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : aux_sym_6119 g M ⊕ κ → aux_sym_3628 g → ℂ := Sum.elim (fun i τ => aux_sym_9136 M τ i) u
  have hU : ∀ i, ComplexNormStruct2 M (B i) (U i) := by
    rintro (j | i)
    exacts [of_finset_lem_118 hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have aux_sym_8118 : ∀ j τ, U (.inl j) τ = aux_sym_9136 M τ j := fun _ _ => rfl
  have h_step_15758 := aux_lem_15184 g M 𝒯 hL 𝔩 τ₀ hN (aux_sym_6119 g M ⊕ κ) B U hU
  have hh : ∀ y : aux_sym_6119 g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (aux_sym_6119 g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (aux_sym_5355 𝔩 τ₀ + 1) (aux_decl_194 B U (aux_sym_179 𝔩 τ₀)) h_step_15758.1 rfl
    h_step_15758.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact aux_mem_lem_148 hL hN B U hU hB aux_sym_8118 T hT y hy hyT
  · intro y hy _
    exact complex_deriv_lem_162 hL hN B U hU hB aux_sym_8118 y hy

end aux_sym_9078.MvpolyMatrixNs56
