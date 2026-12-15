import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2 matrixNormSumDef)
open MatrixLinearNs110

variable {X : Type} {n : ℕ}

private lemma convex_measure_eq_lem_986 (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) :
    witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ = univ.pi fun i => ball (h_step_hyp_11688 i) (ρ i) := by
  ext ζ
  simp [witt_subspace_eq_of_mvpoly_poly_lem, dist_eq_norm]

private lemma convex_eq_lem_8 (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) : IsOpen (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) := by
  rw [convex_measure_eq_lem_986]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convex_le_lem_2 (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) : Convex ℝ (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) := by
  rw [convex_measure_eq_lem_986]
  exact convex_pi fun i _ => convex_ball _ _

private lemma convex_measure_subset_lem_18 {h_step_hyp_11688 c : Space2 n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : h_step_hyp_11688 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - h_step_hyp_11688 i) + (h_step_hyp_11688 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - h_step_hyp_11688 i‖ + ‖h_step_hyp_11688 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma norm_prod_lt_lem (a : Fin n → ℕ) (ζ : Space2 n) :
    ‖MatrixLinearNs72 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [MatrixLinearNs72, norm_prod, Finset.prod_filter]

private lemma convex_measure_ne_zero_lem_84 {a : Fin n → ℕ} {ζ : Space2 n} (h : MatrixLinearNs72 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma mvpoly_poly_eq_lem_712 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space2 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space2 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma poly_eq_lem_88 (T : ArtinGaloisNs88 X n) : IsOpen T.matrix_linear_prop_of_mvpoly_poly_lem_2 :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma convex_measure_exists_of_prod_lem [TopologicalSpace X] (val_fld_6364 : IsAnalyticOrderSumProdEqPred) (val_fld_994 : IsDiffOnDiffContEventuallyPred)
    {U : MatrixLinearNs626 X n} {A : TowerConstants X} {T : ArtinGaloisNs88 X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsMatrixLinearEqPred1430) (hT : T.ConvexMeasureNs1992 U)
    (hθ : T.SchemesCurvesNs26 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (diff_det_eq_of_matrix_lem_6 : A.IsCoreArithmeticIffPred86 U θ) {h_step_hyp_11688 : Space2 n} {ρ : Fin n → ℝ}
    (hsub : witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.CoreArithmeticNs172 j) (hz : A.proj j z = T.ι h_step_hyp_11688) :
    ∃ τ, (T.V.pull (A.proj j)).IsDiffOnDiffMemPred (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) τ ∧ τ h_step_hyp_11688 = z ∧
      ∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2, A.proj j (τ ζ) = T.ι ζ := by
  have h_exists_hyp_148 := hT.2.2
  have hmono : ∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      AbelianHeightsNs166 A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have h_step_hyp_45128 : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (h_step_hyp_45128.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : IsConvexMeasureEventuallyPred28 T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨h_step_hyp_44144, h_step_hyp_30152⟩ := val_fld_6364 n X U T θ a _ hU hT hθ hdisc
    have witt_subspace_eq_zero_lem_174 : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := diff_det_eq_of_matrix_lem_6 _ _ h_step_hyp_44144 h_step_hyp_30152
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [witt_subspace_eq_zero_lem_174]; simp)
  obtain ⟨-, hlift⟩ := val_fld_994 n X A.Z A.G A.π T.ι (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (convex_eq_lem_8 h_step_hyp_11688 ρ) (convex_le_lem_2 h_step_hyp_11688 ρ) (mvpoly_poly_eq_lem_712 T.V.Δ).differentiableOn
    (h_exists_hyp_148.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, h_eq_hyp_2388, h_step_hyp_15398, h_step_hyp_20918⟩ := hlift h_step_hyp_11688 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.CoreArithmeticNs172 j), ⟨convex_eq_lem_8 h_step_hyp_11688 ρ |>.inter (poly_eq_lem_88 T), ?_, ?_⟩,
    by simp [h_step_hyp_15398], fun ζ _ => h_step_hyp_20918 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (h_eq_hyp_2388.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := h_step_hyp_20918 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (h_exists_hyp_148.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (h_exists_hyp_148.2.2 ζ hζ.2).2⟩

private lemma convex_measure_prop_of_log_norm_lem [TopologicalSpace X] (val_fld_6364 : IsAnalyticOrderSumProdEqPred) (val_fld_994 : IsDiffOnDiffContEventuallyPred)
    {U : MatrixLinearNs626 X n} {A : TowerConstants X} {T : ArtinGaloisNs88 X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsMatrixLinearEqPred1430)
    (hT : T.ConvexMeasureNs1992 U) (hθ : T.SchemesCurvesNs26 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (diff_det_eq_of_matrix_lem_6 : A.IsCoreArithmeticIffPred86 U θ) {j : ℕ}
    {f : A.CoreArithmeticNs172 j → ℂ} {M C h_step_hyp_29668 : ℝ}
    (hcan : ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, T.J (T.ι ζ) / MatrixLinearNs72 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / MatrixLinearNs72 a ζ‖ ^ 2)| ≤ h_step_hyp_29668) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) (τ : Space2 n → A.CoreArithmeticNs172 j), (∀ i, 0 < ρ i) → h_step_hyp_11688 ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 →
      witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).IsDiffOnDiffMemPred (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) τ →
      (∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ h_step_hyp_11688)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_hyp_11688)) * ‖T.J (T.ι h_step_hyp_11688)‖ ^ 2)
    {z : A.CoreArithmeticNs172 j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_step_hyp_29668 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have h_eq_hyp_6454 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with h_step_hyp_6264
  set h_step_hyp_11688 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have h_step_hyp_38272 : T.r ≤ R := by linarith
  set s := T.r / R with h_step_hyp_2560
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 h_step_hyp_38272
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : h_step_hyp_11688 ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := ⟨ball_subset_ball (by linarith) hball, h_eq_hyp_6454.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan h_step_hyp_11688 hdom
  have h_step_hyp_8784 : MatrixLinearNs72 a h_step_hyp_11688 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖h_step_hyp_11688 i‖ ≤ R := by
    intro i
    have h1 : ‖h_step_hyp_11688 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖h_step_hyp_11688 i‖ = ‖(h_step_hyp_11688 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖h_step_hyp_11688 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖h_step_hyp_11688 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have h_lt_hyp_184 : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (convex_measure_ne_zero_lem_84 h_step_hyp_8784 h)
    · exact one_pos
  have h_le_hyp_1860 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖h_step_hyp_11688 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [h_step_hyp_2560]; field_simp
    · linarith
  have h_norm_le_hyp_2 : ∀ i, 0 < a i → ρ i ≤ ‖h_step_hyp_11688 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball T.c (2 * T.r) := convex_measure_subset_lem_18 hr hball h_le_hyp_1860
  have hO : ∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [h_norm_le_hyp_2 i hi]
  obtain ⟨τ, hτ, h_step_hyp_15398, h_step_hyp_20918⟩ := convex_measure_exists_of_prod_lem val_fld_6364 val_fld_994 hU hT hθ diff_det_eq_of_matrix_lem_6 hsub hO j z hι.symm
  have hB := hbound h_step_hyp_11688 ρ τ h_lt_hyp_184 hdom hsub hτ h_step_hyp_20918
  rw [h_step_hyp_15398, hι] at hB
  rw [hι] at hκ hl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
    rw [norm_prod_lt_lem, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_lt_hyp_1398 : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + h_step_hyp_29668) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by positivity
    have diff_on_diff_exists_lem_8 : Real.log (‖T.J x / MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2) ≤ κ x + h_step_hyp_29668 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 diff_on_diff_exists_lem_8
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by positivity
  have h_eq_hyp_322 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_step_hyp_29668 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 ≤
        C * M * Real.exp h_step_hyp_29668 * Real.exp (κ x + φ x) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [mvpoly_poly_tot_deg_le_lem_206]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + h_step_hyp_29668) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_lt_hyp_1398 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_step_hyp_29668 * Real.exp (κ x + φ x) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_lt_hyp_96 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_step_hyp_2560, ← inv_pow, inv_div]
  rw [h_lt_hyp_96, mul_assoc (C * M * Real.exp h_step_hyp_29668), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h_eq_hyp_322

theorem convex_measure_eq_lem_872 : IsCoreArithmeticEqPred484 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 common bound polynomial_rings_le_of_finrank_log_lem val_fld_994 val_fld_6364 n N X _ U A T θ κ Λ a hU hcov h_step_hyp_52656 h_cont_hyp_170 hT diff_det_eq_of_matrix_lem_6 j f hf
  obtain ⟨hfhol, hfzero, h_step_hyp_61904⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.AbelianHeightsNs8 π (A.N j).index := (polynomial_rings_le_of_finrank_log_lem X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with h_step_hyp_22732
  have hM : ((U.pull π).mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [h_step_hyp_22732]
    exact (ENNReal.coe_toNNReal h_step_hyp_61904.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) h_cont_hyp_170 (hT γ).2.1
  choose h_step_hyp_3722 h_step_hyp_6940 h_step_hyp_2188 using hSB
  choose h_step_hyp_29668 h_step_hyp_20944 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => h_step_hyp_3722 γ * M * Real.exp (h_step_hyp_29668 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_step_hyp_26958
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := h_step_hyp_6940 γ
    positivity
  have h_eq_hyp_322 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz core_arithmetic_eq_lem_7230
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz core_arithmetic_eq_lem_7230
    have h := convex_measure_prop_of_log_norm_lem val_fld_6364 val_fld_994 hU (hcov.1 γ) (hT γ).1 diff_det_eq_of_matrix_lem_6 (h_step_hyp_20944 γ)
      (mul_nonneg (h_step_hyp_6940 γ) M.2)
      (fun h_step_hyp_11688 ρ τ h1 h2 h3 h4 h5 => h_step_hyp_2188 γ _ π _ f M h_step_hyp_11688 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (core_arithmetic_eq_lem_7230 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_eq_hyp_6454 := (witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n _ (U.pull π) h_eq_hyp_6454).2.2.2.2.2.1 f hfhol
  have h_ideal_hyp_106 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have matrix_linear_mem_lem_2216 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_step_hyp_52656.comp h_ideal_hyp_106 fun _ hz => hz).add (h_cont_hyp_170.comp h_ideal_hyp_106 fun _ hz => hz)).rexp
  have h_cont_eq_hyp := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_cont_eq_hyp hz) (((hfc.norm.pow 2) z hz).mono hsub) ((matrix_linear_mem_lem_2216 z hz).mono hsub)
    fun z' hz' => h_eq_hyp_322 z' hz'.1 hz'.2

end Arithmetic2.MilnorWood.WittSubspaceNs138
