module
public import Proofs.CombinatoricsGraph.IntegralCombinatoricsGraphExists
public import Proofs.AbelianHeights.IntegralHelpersFinrankMatrixLt
public import Proofs.WittSubspace.IntegralWittSubspaceFin

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private theorem abelian_heights_le_lem_1178 {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have h_le_hyp_1604 : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have h_le_hyp_6554 : 0 ≤ U := div_nonneg hH hK0.le
  rw [h_le_hyp_1604] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg h_le_hyp_6554 (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem abelian_heights_exists_lem_98 : IsWittSubspaceEqPred1206 := by
  intro hloc _ h_weighted_homog_hyp_4 N Q err h_step_hyp_26934 k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (matrixLinearDef_1274 a p.1 p.2, matrixLinearDef_708 a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have h_step_hyp_23160 : ∀ q ∈ T', IsMatrixLinearEqZeroPred40 mvpolyPolyDef_1088 (matrixLinearDef_672 a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact matrix_linear_prop_lem_2194 c (hT p hpT).1 hy
  have h_cont_eq_hyp : ConvexMeasureNs58 (N g) T' := by
    intro H hH IsPolyCoeffNatDegLePred6
    obtain ⟨P, hP0, hPdeg, h_step_hyp_52868⟩ := poly_nat_deg_le_of_diff_norm_lem_2 H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      combinatorics_graph_exists_of_ncard_nat_deg_lem hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : matrixLinearDef_1274 a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← h_step_hyp_52868]
    exact hPp
  have h_card_hyp_26 : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, h_step_hyp_20922, h_step_hyp_47216⟩ := h_step_hyp_26934 g (Fin 5) Unit (Fin 4) mvpolyPolyDef_1088 h_card_hyp_26
    (matrix_linear_le_lem_348 (by omega)) F hQ (matrixLinearDef_672 a b c) T' h_step_hyp_23160 h_cont_eq_hyp
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := h_step_hyp_20922
  refine ⟨p, hpT, ?_⟩
  have h_mem_hyp_2010 := (hT p hpT).1
  have h_step_hyp_18508 := witt_subspace_prop_of_fin_place_lem_24 hloc hc hΔ h_mem_hyp_2010 hx hy hdy hx1 hy1
    (fun w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb hD => (hT p hpT).2 w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb hD) h_step_hyp_47216
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ core_arithmetic_exists_lem_828.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) core_arithmetic_exists_lem_828.le
  have hsum := sum_le_lem_836 a b c p.1 p.2
  have hxy := (h_weighted_homog_hyp_4 F a b p.1 p.2 h_mem_hyp_2010 hΔ).1
  simp only [hl, ← Finset.mul_sum] at h_step_hyp_18508
  set S := ∑ j, ht (matrixLinearDef_672 a b c j) + ∑ l, ht (matrixLinearDef_1274 a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have prop_fld_1538 : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) core_arithmetic_exists_lem_828.le).trans
    (div_le_self prop_fld_1538 core_arithmetic_eq_lem_3242)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (matrixLinearDef_672 a b c j) +
      finrank ℚ F * ∑ l, ht (matrixLinearDef_1274 a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at h_step_hyp_18508
  have h_step_hyp_21130 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have h_le_hyp_13786 : S ≤ 405 * (ht a + ht b + ht c) + 400 * logHeightFinrankDef_6 a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have h_lt_hyp_1018 : 0 < (g : ℝ) + 1 := by positivity
  have h_eq_hyp_1326 : logHeightFinrankDef_6 a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * logHeightFinrankDef_6 a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← h_step_hyp_21130]
    calc logHeightFinrankDef_6 a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := h_step_hyp_18508
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h_le_hyp_13786 h_lt_hyp_1018.le) hed
  have hfin := abelian_heights_le_lem_1178 (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) prop_fld_1538
    (by have := k.cast_nonneg (α := ℝ); linarith) h_eq_hyp_1326
  rwa [hM, he, hg] at hfin

end Corollaries.Integral
