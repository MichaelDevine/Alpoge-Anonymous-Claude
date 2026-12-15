import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {n d : ℕ}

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

private lemma inj_norm_prod_lt_lem {y : Space2 d} (h : abelian_heights_eq_lem_3072 y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra coeff_ne_zero_of_val_lem
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm coeff_ne_zero_of_val_lem, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma norm_prod_lt_lem (a : Fin n → ℕ) (ζ : Space2 n) :
    ‖MatrixLinearNs72 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [MatrixLinearNs72, norm_prod, Finset.prod_filter]

private lemma convex_measure_ne_zero_lem_84 {a : Fin n → ℕ} {ζ : Space2 n} (h : MatrixLinearNs72 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma prod_ne_zero_lem_24 {a : Fin n → ℕ} {ζ : Space2 n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def sqrtNormDef (Y : Space2 (d + 2)) : Space2 (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma inj_ne_zero_lem_2 : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma inj_prop_lem_246 {Y : Space2 (d + 2)} (h : Function.Injective Y) :
    Function.Injective (sqrtNormDef Y) := by
  have matrix_linear_le_lem_662 : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne inj_ne_zero_lem_2)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' matrix_linear_le_lem_662, sub_left_inj] at hij'

private lemma convex_measure_eq_lem_84 {y Y : Space2 (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : sqrtNormDef Y = y := by
  have coreArithmeticDef_1900 : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← coreArithmeticDef_1900, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have h_mem_hyp_2608 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← coreArithmeticDef_1900, h0])).resolve_left hl
  have h_le_hyp_11368 : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [sqrtNormDef, h_mem_hyp_2608, sub_zero]
  rw [coreArithmeticDef_1900 j, div_eq_iff h_le_hyp_11368]
  linear_combination (-Y j) * e1

private lemma cont_eq_of_inj_lem {O : Set (Space2 n)} {Y : Space2 n → Space2 (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => sqrtNormDef (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne inj_ne_zero_lem_2)

private lemma convex_measure_prop_of_log_norm_lem [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : IsMvpolyPolyContNeZeroPred)
    {U : MatrixLinearNs626 X n} {T : ArtinGaloisNs88 X n} {y : X → Space2 (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C h_step_hyp_29668 : ℝ} (hT : T.ConvexMeasureNs1992 U) (hcover : T.V.AbelianHeightsNs8 π e) (hlift : IsContInjExistsPred y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.CombinatoricsGraphNs832 y a)
    (hcan : ∀ ζ ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2, T.J (T.ι ζ) / MatrixLinearNs72 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / MatrixLinearNs72 a ζ‖ ^ 2)| ≤ h_step_hyp_29668) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_step_hyp_11688 : Space2 n) (ρ : Fin n → ℝ) (τ : Space2 n → X'), (∀ i, 0 < ρ i) → h_step_hyp_11688 ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 →
      witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsDiffOnDiffMemPred (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2) τ →
      (∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2, π (τ ζ) = T.ι ζ) →
        ‖f (τ h_step_hyp_11688)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_hyp_11688)) * ‖T.J (T.ι h_step_hyp_11688)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_step_hyp_29668 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have h_eq_hyp_6454 := hT.1.1
  obtain ⟨-, hr, h_exists_hyp_148⟩ := hT
  set h_step_hyp_11688 := T.V.p (π z)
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
  obtain ⟨l, Y, h_step_hyp_33266, h_exists_hyp_348, h_step_hyp_6808, h_le_hyp_1480⟩ := hmono
  have hinj : ∀ ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine inj_norm_prod_lt_lem fun hg => ?_
    have h1 := (h_le_hyp_1480 ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact prod_ne_zero_lem_24 (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have h_step_hyp_21624 : T.V.IsDiffOnDiffMemPred {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(convex_eq_lem_8 h_step_hyp_11688 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      h_exists_hyp_148.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => h_exists_hyp_148.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have h_closed_hyp_32 : {ζ ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ ∩ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : h_step_hyp_11688 ∈ witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ := fun i => by simpa using h_lt_hyp_184 i
  obtain ⟨τ, hτ, h_step_hyp_15398, h_step_hyp_20918⟩ := lift n (d + 2) e X X' T.V y π (witt_subspace_eq_of_mvpoly_poly_lem h_step_hyp_11688 ρ) T.ι (fun ζ => sqrtNormDef (Y ζ)) h_step_hyp_11688 z hcover
    hlift (convex_eq_lem_8 h_step_hyp_11688 ρ) (convex_le_lem_2 h_step_hyp_11688 ρ) h_step_hyp_21624 (cont_eq_of_inj_lem (h_exists_hyp_348.mono hsub) hinj)
    (fun ζ hζ => ⟨inj_prop_lem_246 (hinj ζ hζ),
      fun hΔ => convex_measure_eq_lem_84 (h_step_hyp_6808 ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [h_closed_hyp_32] at hτ
  have hB := hbound h_step_hyp_11688 ρ τ h_lt_hyp_184 hdom hsub hτ fun ζ hζ => h_step_hyp_20918 ζ hζ.1 hζ.2.2
  rw [h_step_hyp_15398, hι] at hB
  rw [hι] at hκ hl
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
    rw [norm_prod_lt_lem, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_lt_hyp_1398 : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + h_step_hyp_29668) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by positivity
    have diff_on_diff_exists_lem_8 : Real.log (‖T.J (π z) / MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2) ≤ κ (π z) + h_step_hyp_29668 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 diff_on_diff_exists_lem_8
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by positivity
  have h_eq_hyp_322 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_step_hyp_29668 * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 ≤
        C * M * Real.exp h_step_hyp_29668 * Real.exp (κ (π z) + φ (π z)) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [mvpoly_poly_tot_deg_le_lem_206]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + h_step_hyp_29668) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_lt_hyp_1398 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_step_hyp_29668 * Real.exp (κ (π z) + φ (π z)) * ‖MatrixLinearNs72 a h_step_hyp_11688‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_lt_hyp_96 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_step_hyp_2560, ← inv_pow, inv_div]
  rw [h_lt_hyp_96, mul_assoc (C * M * Real.exp h_step_hyp_29668), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h_eq_hyp_322

theorem convex_measure_eq_lem_5856 : IsMatrixLinearEqPred1818 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, h_step_hyp_61904⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have h_step_hyp_57016 := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.polynomial_rings_mem_lem_2 y κ v) U.Ω := (h_step_hyp_57016 v).2.1
  have h_step_hyp_52656 : ContinuousOn κ U.Ω := by
    have h := (h_step_hyp_57016 (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [MatrixLinearNs626.polynomial_rings_mem_lem_2]
  set M : ℝ≥0 := ((U.pull π).mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.polynomial_rings_mem_lem_2 y κ v (π z)))).toNNReal
    with h_step_hyp_22732
  have hM : ((U.pull π).mass_2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.polynomial_rings_mem_lem_2 y κ v (π z)))) ≤ M := by
    rw [h_step_hyp_22732]
    exact (ENNReal.coe_toNNReal h_step_hyp_61904.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.polynomial_rings_mem_lem_2 y κ v) hU (hA.covers.1 γ) hφc ((h_step_hyp_57016 v).2.2 γ)
  choose h_step_hyp_3722 h_step_hyp_6940 h_step_hyp_2188 using hSB
  choose h_step_hyp_29668 h_step_hyp_20944 using hA.canonical
  set K : Fin N → ℝ := fun γ => h_step_hyp_3722 γ * M * Real.exp (h_step_hyp_29668 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_step_hyp_26958
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := h_step_hyp_6940 γ
    positivity
  have h_eq_hyp_322 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.polynomial_rings_mem_lem_2 y κ v (π z)) := by
    intro z hz core_arithmetic_eq_lem_7230
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz core_arithmetic_eq_lem_7230
    have hcover : (T γ).V.AbelianHeightsNs8 π e :=
      ((witt_subspace_eq_of_mvpoly_poly_lem_350.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := convex_measure_prop_of_log_norm_lem lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (h_step_hyp_20944 γ) (mul_nonneg (h_step_hyp_6940 γ) M.2)
      (fun h_step_hyp_11688 ρ τ h1 h2 h3 h4 h5 => h_step_hyp_2188 γ X' π e f M h_step_hyp_11688 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (core_arithmetic_eq_lem_7230 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_eq_hyp_6454 := (witt_subspace_eq_of_mvpoly_poly_lem_350.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X' (U.pull π) h_eq_hyp_6454).2.2.2.2.2.1 f hfhol
  have h_ideal_hyp_106 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have matrix_linear_mem_lem_2216 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.polynomial_rings_mem_lem_2 y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_step_hyp_52656.comp h_ideal_hyp_106 fun _ hz => hz).add (hφc.comp h_ideal_hyp_106 fun _ hz => hz)).rexp
  have h_cont_eq_hyp := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_cont_eq_hyp hz) (((hfc.norm.pow 2) z hz).mono hsub) ((matrix_linear_mem_lem_2216 z hz).mono hsub)
    fun z' hz' => h_eq_hyp_322 z' hz'.1 hz'.2

end Arithmetic2.MilnorWood.MatrixLinearNs110
