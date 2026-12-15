import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.Core
open Hyperbolic (Space2 matrixNormSumDef)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma matrix_linear_prop_lem_682 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ}
    (hB : U.MatrixLinearNs220 B) (k : ℕ) : U.MatrixLinearNs220 ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, matrix_linear_le_lem_250, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact matrix_linear_le_lem_250 _ _ ih hB

private lemma matrix_linear_prop_lem_1384 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ ψ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (hψ : U.MatrixLinearNs48 ψ) : U.MatrixLinearNs48 (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, matrix_linear_le_lem_250, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', matrix_linear_le_lem_250 _ _ hB hC, matrix_linear_le_lem_250 _ _ hB' hC', by abel⟩

private lemma matrix_linear_prop_lem_540 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (k : ℕ) : U.MatrixLinearNs48 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', matrix_linear_prop_lem_682 hM hU hB k, matrix_linear_prop_lem_682 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma matrix_linear_prop_lem_1646 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.MatrixLinearNs48 φ) (k : ℤ) : U.MatrixLinearNs48 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', matrix_linear_prop_lem_682 hM hU hB j, matrix_linear_prop_lem_682 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, matrix_linear_prop_lem_682 hM hU hB' j, matrix_linear_prop_lem_682 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma matrix_linear_prop_lem_1774 {U : MatrixLinearNs626 X n} {φ : X → ℝ} (hφ : U.MatrixLinearNs48 φ) : U.ConvexMeasureAlgebraNs φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma matrix_linear_prop_lem_586 (hM : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ψ κ : X → ℝ}
    (hψ : U.MatrixLinearNs48 ψ) (hκ : U.MatrixLinearNs48 κ) (v : ℤ × ℤ × ℤ) : U.MatrixLinearNs48 (U.coreArithmeticDef_1216 ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.MatrixLinearNs48 U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact matrix_linear_prop_lem_1384 hM hU (matrix_linear_prop_lem_1384 hM hU (matrix_linear_prop_lem_1646 hM hU hα' _)
    (matrix_linear_prop_lem_1646 hM hU hψ _)) (matrix_linear_prop_lem_1646 hM hU hκ _)

end Weights

private lemma matrix_linear_eq_lem_7900 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.coreArithmeticDef_1216 ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.coreArithmeticDef_1216 ψ κ v := by
  simp only [MatrixLinearNs626.coreArithmeticDef_1216, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma matrix_linear_eq_lem_13042 (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma matrix_linear_le_of_submodule_lem_82 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem matrix_linear_eq_lem_11046 : IsCoreArithmeticEqPred2890 := by
  intro l card_le_of_mvpoly_poly_lem_20 core_arithmetic_eq_lem_11594 polynomial_rings_le_of_finrank_log_lem deep artin_galois_eq_lem_1622 n m M X _ A U V ψ κ θ v hD h_step_hyp_30200 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, infPlaceFinPlaceDiscrDef⟩ := h_step_hyp_30200
  have h_step_hyp_41956 : U.IsMatrixLinearEqPred1430 := hD.core_arithmetic_prop_lem_162
  have hUs : U.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_41956.1
  obtain ⟨-, -, -, -, -, h_eq_hyp_4974, h_step_hyp_4644, -, h_step_hyp_55290⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hUs
  obtain ⟨c, h_mem_hyp_1262, h_step_hyp_39234⟩ := hD.free
  have h_step_hyp_51656 : U.MatrixLinearNs220 ((c : ℝ) • U.α) := matrix_linear_prop_lem_682 l.matrix_linear_prop_of_norm_lem_16 hUs h_step_hyp_4644 c
  have hκ : U.MatrixLinearNs48 κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_mem_hyp_1262, h_step_hyp_51656, (add_sub_cancel_right _ _).symm⟩
  have h_eq_hyp_5456 : U.MatrixLinearNs48 ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_step_hyp_39234, h_step_hyp_51656, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.ConvexMeasureAlgebraNs ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (matrix_linear_prop_lem_1774 h_eq_hyp_5456)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have h_step_hyp_57016 : U.MatrixLinearNs48 (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) := matrix_linear_prop_lem_586 l.matrix_linear_prop_of_norm_lem_16 hUs h_eq_hyp_5456 hκ v
  obtain ⟨h_step_hyp_36406, h_step_hyp_48592, h_step_hyp_7674, h_step_hyp_35636⟩ := l.change (n + 1) X U V J h_step_hyp_41956 hUV
  have hVs : V.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_36406.1
  obtain ⟨-, -, -, -, -, -, h_step_hyp_53682, -, h_step_hyp_47078⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) X V hVs
  obtain ⟨T, I, -, h_prime_mem_hyp_6, h_mem_hyp_3372, -⟩ := core_arithmetic_eq_lem_11594.common (n + 1) X U V V J J h_step_hyp_41956 hUV hUV
  obtain ⟨-, -, h_step_hyp_25846, h_step_hyp_584⟩ := l.change (n + 1) X V T I h_step_hyp_36406 h_mem_hyp_3372
  have h_le_hyp_13234 : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).core_arithmetic_eq_lem_244 ((κ + ((i : ℕ) : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.convex_measure_eq_lem_7024 (κ + ((i : ℕ) : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ h_step_hyp_41956 hD.bound hD.val_fld_6756 hψ
      (matrix_linear_prop_lem_1384 l.matrix_linear_prop_of_norm_lem_16 hUs hκ (matrix_linear_prop_lem_540 l.matrix_linear_prop_of_norm_lem_16 hUs h_step_hyp_57016 i)) η hη
  have h_step_hyp_18880 := artin_galois_eq_lem_1622 n X A U V J κ θ h_step_hyp_41956 hκ hD.boundary.1 hD.IsAbsExistsPred328 hD.finite hUV η hη
  obtain ⟨j, hdj, h_step_hyp_34316⟩ := ((Filter.eventually_all.2 h_le_hyp_13234).and h_step_hyp_18880).exists
  obtain ⟨h_lt_hyp_36, h_step_hyp_45630, -⟩ := polynomial_rings_le_of_finrank_log_lem X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.AbelianHeightsNs8 π e := h_step_hyp_45630 (n + 1) U
  obtain ⟨h_step_hyp_52216, -, -, -, h_step_hyp_53120⟩ := h_step_hyp_35636 _ π e hcov
  obtain ⟨h_step_hyp_39160, -, -, -, h_step_hyp_15818⟩ := h_step_hyp_584 _ π e h_step_hyp_52216
  obtain ⟨hWs, h_tot_deg_le_hyp, -⟩ := l.cover (n + 1) X _ V π e hVs h_step_hyp_52216
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := by exact_mod_cast h_lt_hyp_36
  refine ⟨fun k => (((dim ((V.pull π).matrix_linear_eventually_lem_2 ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨coeff_ne_zero_of_val_lem, -, -, -, -, h_eq_hyp_7388⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_step_hyp_59616, -, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 (n + 1) _ (V.pull π) hWs
    have h_eq_hyp_9156 := card_le_of_mvpoly_poly_lem_20.val_fld_3290 n _ (V.pull π) 0 hWs h_step_hyp_59616
    obtain ⟨L, val_fld_5668, hL2, val_fld_4420⟩ := (h_eq_hyp_9156.and ((h_eq_hyp_7388 _ (V.pull π) hWs).and h_step_hyp_34316)).exists
    obtain ⟨hCs, h_step_hyp_45570, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_eq_hyp_5310, -, -, -⟩ := l.matrix_linear_prop_of_norm_lem_16 1 _ ((V.pull π).poly_eq_lem_2 L) hCs
    have val_fld_5594 : ((V.pull π).poly_eq_lem_2 L).degree_2 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have h_eq_hyp_6554 := val_fld_5668 k hk
    simp only [zero_add] at h_eq_hyp_6554
    have h_eq_hyp_1778 := card_le_of_mvpoly_poly_lem_20.val_fld_1850 _ ((V.pull π).poly_eq_lem_2 L) 0 k hCs h_eq_hyp_5310 hk
    simp only [zero_add] at h_eq_hyp_1778
    rw [matrix_linear_eq_lem_13042 (fun i => (dim ((V.pull π).matrix_linear_eventually_lem_2 ((i : ℝ) • (V.pull π).α)) : ℤ)), h_eq_hyp_6554,
      Int.cast_natCast, h_eq_hyp_1778, val_fld_5594, h_step_hyp_45570, h_tot_deg_le_hyp, le_div_iff₀ matrix_linear_eq_zero_lem_1192]
    have h_eq_hyp_112 := val_fld_4420
    push_cast at h_eq_hyp_112 ⊢
    nlinarith
  · intro k hk
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have h_step_hyp_63370 : V.MatrixLinearNs220 U.α := h_step_hyp_48592 _ h_step_hyp_4644
    have hφ : V.ConvexMeasureAlgebraNs (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_step_hyp_53682) (Submodule.smul_mem _ t (Submodule.subset_span h_step_hyp_63370))
    have h_step_hyp_7254 := (core_arithmetic_eq_lem_11594.abelian_heights_ne_zero_lem_372 n X V h_step_hyp_36406).2.2 U.α h_step_hyp_63370 t
    have hhom := (core_arithmetic_eq_lem_11594.val_fld_806 n X V _ h_step_hyp_36406 hφ).2.1 k core_arithmetic_exists_lem_758
    have h_eq_hyp_8672 := (core_arithmetic_eq_lem_11594.val_fld_3864 n X V T I _ h_step_hyp_36406 h_mem_hyp_3372 (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have h_step_hyp_23524 : T.α = U.α := by
      funext x
      simp only [MatrixLinearNs626.α, h_prime_mem_hyp_6]
    have h_step_hyp_37860 : V.ConvexMeasureAlgebraNs ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_53682)
    have h_log_hyp_276 := core_arithmetic_eq_lem_11594.lowerBound n e X _ T π ((k : ℝ) • V.α) (h_mem_hyp_3372.1) h_step_hyp_39160 (h_step_hyp_25846 _ h_step_hyp_37860)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_step_hyp_47078 _ h_step_hyp_37860).1.comp h_step_hyp_52216.1.continuousOn fun _ hx => hx)
    rw [(h_step_hyp_15818 _ hcont).2.2.1] at h_log_hyp_276
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [h_step_hyp_23524, smul_add, smul_smul, ht, mul_div_cancel₀ _ core_arithmetic_exists_lem_758.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_eq_hyp_8672, hhom] at h_log_hyp_276
    have key : (k : ℝ) ^ (n + 1) * (V.deg_ne_lem + t * ((n + 1) * V.IsAbsEventuallyPred14 U.α)) =
        (k : ℝ) ^ (n + 1) * V.deg_ne_lem - (2 * n + 4) * k ^ n * ((n + 1) * V.IsAbsEventuallyPred14 U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have deriv_coeff_nat_deg_le_lem_6 : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ matrix_linear_eq_zero_lem_1192, ← key]
    have := mul_le_mul_of_nonneg_left h_step_hyp_7254 deriv_coeff_nat_deg_le_lem_6
    have hdim : (((V.pull π).matrix_linear_eventually_lem_2 (((k : ℝ) • V.α) ∘ π))) = (V.pull π).matrix_linear_eventually_lem_2 ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_log_hyp_276
    nlinarith
  · intro k h_abs_le_hyp_130
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have h_step_hyp_45010 : U.ConvexMeasureAlgebraNs (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) := matrix_linear_prop_lem_1774 h_step_hyp_57016
    have h_step_hyp_37860 : V.ConvexMeasureAlgebraNs ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_hyp_53682)
    have hβ : V.ConvexMeasureAlgebraNs (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (h_step_hyp_7674 _ h_step_hyp_45010) (Submodule.subset_span h_step_hyp_53682)
    have hmul := (core_arithmetic_eq_lem_11594.val_fld_2960 (n + 1) X _ V π e ((k : ℝ) • V.α) (U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v - V.α) h k h_step_hyp_36406
      h_step_hyp_52216 h_step_hyp_37860 hβ hh infPlaceFinPlaceDiscrDef).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_step_hyp_55290 _ (Submodule.smul_mem _ _ h_step_hyp_45010)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_step_hyp_53120 _ hcont).2.2.1] at hmul
    have hsub := hD.combinatoricsGraphDef_72 ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [matrix_linear_eq_lem_7900] at hsub
    obtain ⟨h_step_hyp_58358, -, -, -, -, h_step_hyp_33632, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have h_step_hyp_36102 : U.ConvexMeasureAlgebraNs (κ + (k : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (matrix_linear_prop_lem_1774 hκ) (Submodule.smul_mem _ _ h_step_hyp_45010)
    have := ((l.val_fld_2340 (n + 1) _ (U.pull π) h_step_hyp_58358).2 _ (h_step_hyp_33632 _ h_step_hyp_36102)).2.1
    have hle : dim ((V.pull π).matrix_linear_eventually_lem_2 ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).core_arithmetic_eq_lem_244 ((κ + (k : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (matrix_linear_le_of_submodule_lem_82 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).matrix_linear_eventually_lem_2 ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.convex_measure_eq_lem_7024 (κ + (k : ℝ) • U.coreArithmeticDef_1216 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ matrix_linear_eq_zero_lem_1192]
    linarith

end Arithmetic2.MilnorWood.Core
