module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

private theorem artin_galois_le_lem_392 (j : ℕ) : 0 ≤ E.expDef_24 j := by
  unfold expDef_24
  have := E.g.val_fld_5168
  positivity

private theorem artin_galois_le_lem_2658 (j : ℕ) : E.g.β ≤ E.expDef_24 j := by
  unfold expDef_24
  have hb := E.g.val_fld_5168
  have hη := E.g.val_fld_6058
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem artin_galois_le_lem_2794 {i j : ℕ} (h : i ≤ j) : E.expDef_24 i ≤ E.expDef_24 j := by
  unfold expDef_24
  have hb := E.g.val_fld_5168
  have hη := E.g.val_fld_6058
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem artin_galois_le_lem_698 : (5 : ℝ) ≤ E.P := by
  have := E.core_arithmetic_le_lem_6742
  exact_mod_cast this

private theorem artin_galois_lt_lem_206 (j : ℕ) : E.expDef_24 (j + E.m₁) = E.P * E.expDef_24 j := by
  unfold expDef_24
  have hP : (0 : ℝ) < E.P := by linarith [artin_galois_le_lem_698 E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.IsConvexMeasureLePred64, Real.exp_log hP]
  ring

private theorem artin_galois_lt_lem_490 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) :
    V.2 < E.CoreArithmeticNs2718 ∧ E.CoreArithmeticNs2718 - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.CoreArithmeticNs2718 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.prop_fld_324
  have h1 := Nat.div_add_mod (E.CoreArithmeticNs2718 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - x.2) hm
  simp only [IsLogExpLePred8]
  rw [mul_comm] at h1
  generalize (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem artin_galois_le_lem_944 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.artinGaloisDef_166 V) : k * E.m₁ ≤ V.2 := by
  unfold artinGaloisDef_166 at hk
  exact (Nat.le_div_iff_mul_le E.prop_fld_324).1 (by omega)

private theorem artin_galois_eq_lem_4418 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k : ℕ}
    (hk : k < E.artinGaloisDef_166 V) : E.artinGaloisDef_298 (E.matrixLinearDef_1342 V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := artin_galois_lt_lem_490 E hV
  have artin_galois_eq_lem_8704 := artin_galois_le_lem_944 E hk
  have hm : 0 < E.m₁ := E.prop_fld_324
  simp only [artinGaloisDef_298, matrixLinearDef_1342]
  have e : E.CoreArithmeticNs2718 - 1 - (V.2 - k * E.m₁) = (E.CoreArithmeticNs2718 - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at artin_galois_eq_lem_8704 ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem artin_galois_exists_lem_564 (f : ℕ → ℕ) {h j : ℕ} (hj : j < Local2.CoreArithmeticNs132.sumDef_474 f h) :
    ∃ i < h, Local2.CoreArithmeticNs132.sumDef_474 f i ≤ j ∧ j < Local2.CoreArithmeticNs132.sumDef_474 f (i + 1) := by
  induction h with
  | zero => simp [Local2.CoreArithmeticNs132.sumDef_474] at hj
  | succ h ih =>
    by_cases hlt : j < Local2.CoreArithmeticNs132.sumDef_474 f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem artin_galois_le_lem_3320 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.expDef_24 (E.matrixLinearDef_1342 V k).2 / E.P ≤ E.IsArtinGaloisEqZeroPred6 f V k ∧
      E.IsArtinGaloisEqZeroPred6 f V k ≤ E.expDef_24 (E.matrixLinearDef_1342 V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [artin_galois_le_lem_698 E]
  have h0 := artin_galois_le_lem_392 E (E.matrixLinearDef_1342 V k).2
  have hd : E.expDef_24 (E.matrixLinearDef_1342 V k).2 / E.P ≤ E.expDef_24 (E.matrixLinearDef_1342 V k).2 := div_le_self h0 hP
  unfold IsArtinGaloisEqZeroPred6
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem artin_galois_lt_lem_284 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k : ℕ} (hk : k < E.artinGaloisDef_166 V) :
    E.IsLogExpLePred8 (E.matrixLinearDef_1342 V k) = V ∧ (E.matrixLinearDef_1342 V k).2 < E.CoreArithmeticNs2718 := by
  obtain ⟨hV2, -⟩ := artin_galois_lt_lem_490 E hV
  have artin_galois_eq_lem_8704 := artin_galois_le_lem_944 E hk
  have hn := artin_galois_eq_lem_4418 E hV hk
  refine ⟨?_, ?_⟩
  · change (E.MatrixLinearNs718⁻¹ ^ E.artinGaloisDef_298 (E.matrixLinearDef_1342 V k).2 * (E.matrixLinearDef_1342 V k).1,
      (E.matrixLinearDef_1342 V k).2 + E.artinGaloisDef_298 (E.matrixLinearDef_1342 V k).2 * E.m₁) = V
    rw [hn]
    simp only [matrixLinearDef_1342]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel artin_galois_eq_lem_8704
  · simp only [matrixLinearDef_1342]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem artin_galois_lt_lem_254 (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.CoreArithmeticNs2718) :
    E.matrixLinearDef_1342 (E.IsLogExpLePred8 x) (E.artinGaloisDef_298 x.2) = x ∧ E.artinGaloisDef_298 x.2 < E.artinGaloisDef_166 (E.IsLogExpLePred8 x) := by
  have hm : 0 < E.m₁ := E.prop_fld_324
  refine ⟨?_, ?_⟩
  · simp only [matrixLinearDef_1342, IsLogExpLePred8, artinGaloisDef_298]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [artinGaloisDef_166, IsLogExpLePred8, artinGaloisDef_298]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ = B
    omega

theorem artin_galois_eq_lem_2306 (f : ArtinGaloisNs950 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) :
    Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) = E.sumDef_312 f V := by
  unfold Local2.CoreArithmeticNs132.sumDef_474 sumDef_312
  refine Finset.sum_nbij' (E.matrixLinearDef_1342 V) (fun x => E.artinGaloisDef_298 x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.artinGaloisDef_166 V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := artin_galois_lt_lem_284 E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (artin_galois_lt_lem_254 E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact artin_galois_eq_lem_4418 E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (artin_galois_lt_lem_254 E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [IsArtinGaloisLtPred58, if_pos (Finset.mem_range.1 hk)]

theorem artin_galois_le_lem_3190 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.IsArtinGaloisEqZeroPred6 f V k := by
  exact le_trans (div_nonneg (artin_galois_le_lem_392 E _) (Nat.cast_nonneg _)) (artin_galois_le_lem_3320 E f V k).1

theorem artin_galois_le_lem_3630 (f : ArtinGaloisNs950 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k k' : ℕ} (h_le_hyp_916 : k ≤ k')
    (hk' : k' < E.artinGaloisDef_166 V) : E.IsArtinGaloisEqZeroPred6 f V k' ≤ E.IsArtinGaloisEqZeroPred6 f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [artin_galois_le_lem_698 E]
  have hkm' := artin_galois_le_lem_944 E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ h_le_hyp_916
  have hle : E.expDef_24 (E.matrixLinearDef_1342 V k').2 ≤ E.expDef_24 (E.matrixLinearDef_1342 V k).2 :=
    artin_galois_le_lem_2794 E (Nat.sub_le_sub_left hkk' _)
  unfold IsArtinGaloisEqZeroPred6
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' h_le_hyp_916)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le h_le_hyp_916 with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have schemes_curves_mem_lem_272 : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at schemes_curves_mem_lem_272
    simp only [matrixLinearDef_1342]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at schemes_curves_mem_lem_272 hkk' ⊢
      generalize k' * E.m₁ = M' at schemes_curves_mem_lem_272 hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at schemes_curves_mem_lem_272 hkk' ⊢
      generalize k' * E.m₁ = M' at schemes_curves_mem_lem_272 hkk' hkm' ⊢
      omega
    rw [e1, artin_galois_lt_lem_206, le_div_iff₀ hP]
    have := artin_galois_le_lem_2794 E e2
    nlinarith
  · exact hle

theorem artin_galois_eq_zero_lem_712 (f : ArtinGaloisNs950 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {j : ℕ}
    (hj : E.sumDef_312 f V ≤ j) : E.artinGaloisDef_1282 f V j = 0 := by
  unfold artinGaloisDef_1282
  apply Local2.CoreArithmeticNs132.combinatorics_graph_eq_zero_lem_254
  rw [artin_galois_eq_lem_2306 E f hV]
  exact hj

theorem artin_galois_le_lem_1994 (f : ArtinGaloisNs950 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) :
    Antitone (E.artinGaloisDef_1282 f V) ∧ ∀ j, 0 ≤ E.artinGaloisDef_1282 f V j := by
  have hμ : ∀ i < E.artinGaloisDef_166 V, 0 ≤ E.IsArtinGaloisEqZeroPred6 f V i := fun i _ => artin_galois_le_lem_3190 E f V i
  exact ⟨Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_2102 hμ, fun j => Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_702 hμ j⟩

theorem artin_galois_eq_zero_lem_476 (f : ArtinGaloisNs950 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.CoreArithmeticNs2718) (h_step_hyp_50318 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) (j : ℕ) :
    (E.artinGaloisDef_1282 f V j - E.artinGaloisDef_1282 f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.artinGaloisDef_1282 f V j - E.artinGaloisDef_1282 f V (j + 1)) ∧
      E.artinGaloisDef_1282 f V j - E.artinGaloisDef_1282 f V (j + 1) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁) := by
  have h_step_hyp_29356 := artin_galois_le_lem_698 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.val_fld_5168
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have h_step_hyp_61668 := artin_galois_le_lem_392 E (E.CoreArithmeticNs2718 - E.m₁)
  unfold artinGaloisDef_1282
  by_cases hj : Local2.CoreArithmeticNs132.sumDef_474 (E.IsArtinGaloisLtPred58 f V) (E.artinGaloisDef_166 V) ≤ j
  · rw [Local2.CoreArithmeticNs132.combinatorics_graph_eq_zero_lem_254 hj, Local2.CoreArithmeticNs132.combinatorics_graph_eq_zero_lem_254 (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := artin_galois_exists_lem_564 (E.IsArtinGaloisLtPred58 f V) hj
    rw [Local2.CoreArithmeticNs132.combinatorics_graph_eq_lem_2556 hi h1 h2]
    have hdi : E.IsArtinGaloisLtPred58 f V i ≠ 0 := by
      rw [Local2.CoreArithmeticNs132.mono_eq_lem_30] at h2
      omega
    have hfi : f (E.matrixLinearDef_1342 V i).1 (E.matrixLinearDef_1342 V i).2 ≠ 0 := by
      simpa only [IsArtinGaloisLtPred58, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, det_eq_lem_132⟩ := artin_galois_le_lem_3320 E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := artin_galois_le_lem_2658 E (E.matrixLinearDef_1342 V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expDef_24 (E.matrixLinearDef_1342 V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact det_eq_lem_132.trans (artin_galois_le_lem_2794 E (by omega))

theorem artin_galois_le_lem_390 {ι : Type} [Fintype ι] {f : ι → ArtinGaloisNs950 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.ArtinGaloisStruct502 f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) (j : ℕ) :
    E.artinGaloisDef_1282 (sumDef_508 f) V j ≤ F * Λ / E.P := by
  have h_step_hyp_29356 := artin_galois_le_lem_698 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.prop_fld_1696
  have mvpoly_poly_ideal_exists_lem_42 : ∀ k < E.artinGaloisDef_166 V, E.IsArtinGaloisLtPred58 (sumDef_508 f) V k ≠ 0 →
      E.expDef_24 ((E.matrixLinearDef_1342 V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.matrixLinearDef_1342 V k).1 (E.matrixLinearDef_1342 V k).2 ≠ 0 := by
      simpa only [IsArtinGaloisLtPred58, if_pos hk, sumDef_508] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.sqrt_le_lem_104 a _ _ ha
  have h_step_hyp_22144 : ∀ i < E.artinGaloisDef_166 V, E.IsArtinGaloisLtPred58 (sumDef_508 f) V i ≠ 0 → E.IsArtinGaloisEqZeroPred6 (sumDef_508 f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold IsArtinGaloisEqZeroPred6
    split_ifs with h_eq_hyp_6100
    · exact div_le_div_of_nonneg_right ((artin_galois_le_lem_2794 E (Nat.le_succ _)).trans (mvpoly_poly_ideal_exists_lem_42 i hi hdi)) hP.le
    · push_neg at h_eq_hyp_6100
      obtain ⟨k, hk, hdk⟩ := h_eq_hyp_6100
      have artin_galois_eq_lem_8704 := artin_galois_le_lem_944 E hi
      have schemes_curves_mem_lem_272 : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at schemes_curves_mem_lem_272
      have hk' := mvpoly_poly_ideal_exists_lem_42 k (lt_trans hk hi) hdk
      simp only [matrixLinearDef_1342] at hk' ⊢
      have e1 : E.expDef_24 (V.2 - k * E.m₁) = E.P * E.expDef_24 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← artin_galois_lt_lem_206]
        congr 1
        generalize k * E.m₁ = M at schemes_curves_mem_lem_272 ⊢
        generalize i * E.m₁ = M' at schemes_curves_mem_lem_272 artin_galois_eq_lem_8704 ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at schemes_curves_mem_lem_272 ⊢
        generalize i * E.m₁ = M' at schemes_curves_mem_lem_272 artin_galois_eq_lem_8704 ⊢
        omega
      have h3 := artin_galois_le_lem_2794 E e2
      have h4 := artin_galois_le_lem_2794 E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.artinGaloisDef_1282 (sumDef_508 f) V j ≤ E.artinGaloisDef_1282 (sumDef_508 f) V 0 :=
        (artin_galois_le_lem_1994 E (sumDef_508 f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.artinGaloisDef_166 V), (E.IsArtinGaloisLtPred58 (sumDef_508 f) V i : ℝ) * E.IsArtinGaloisEqZeroPred6 (sumDef_508 f) V i := by
        unfold artinGaloisDef_1282
        exact Local2.CoreArithmeticNs132.matrix_linear_ne_zero_lem_820
    _ ≤ ∑ i ∈ Finset.range (E.artinGaloisDef_166 V), (E.IsArtinGaloisLtPred58 (sumDef_508 f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.IsArtinGaloisLtPred58 (sumDef_508 f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (h_step_hyp_22144 i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.sumDef_312 (sumDef_508 f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← artin_galois_eq_lem_2306 E (sumDef_508 f) hV]
        unfold Local2.CoreArithmeticNs132.sumDef_474
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.sum_le_of_log_lem V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem artin_galois_eq_zero_lem_32 (f : ArtinGaloisNs950 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.CoreArithmeticNs2718) (h_step_hyp_50318 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) {k : ℕ} (hk : k < E.artinGaloisDef_166 V) (h_inj_hyp_240 : E.IsArtinGaloisLtPred58 f V k ≠ 0) :
    (∀ j, E.artinGaloisDef_1208 f V k j ≤ E.artinGaloisDef_1282 f V j) ∧ (∀ j, E.sumDef_312 f V ≤ j → E.artinGaloisDef_1208 f V k j = 0) ∧
      ∀ j, E.artinGaloisDef_1208 f V k j - E.artinGaloisDef_1208 f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.artinGaloisDef_1208 f V k j - E.artinGaloisDef_1208 f V k (j + 1) ∧
          E.artinGaloisDef_1208 f V k j - E.artinGaloisDef_1208 f V k (j + 1) ≤ E.expDef_24 (E.matrixLinearDef_1342 V k).2) := by
  have h_step_hyp_29356 := artin_galois_le_lem_698 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.val_fld_5168
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.artinGaloisDef_166 V, 0 ≤ E.IsArtinGaloisEqZeroPred6 f V i := fun i _ => artin_galois_le_lem_3190 E f V i
  have hanti : ∀ i k, i ≤ k → k < E.artinGaloisDef_166 V → E.IsArtinGaloisEqZeroPred6 f V k ≤ E.IsArtinGaloisEqZeroPred6 f V i :=
    fun i k hik hk => artin_galois_le_lem_3630 E f hV hik hk
  have hle : ∀ j, E.artinGaloisDef_1208 f V k j ≤ E.artinGaloisDef_1282 f V j := fun j =>
    (Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_2988 (hμ k hk) j).trans (Local2.CoreArithmeticNs132.combinatorics_graph_le_lem_1718 hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [artin_galois_eq_zero_lem_712 E f hV hj] at h1
    have h0 : 0 ≤ E.artinGaloisDef_1208 f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, det_eq_lem_132⟩ := artin_galois_le_lem_3320 E f V k
    have htμ : E.g.β / E.sc.T ≤ E.IsArtinGaloisEqZeroPred6 f V k := by
      have hbl := artin_galois_le_lem_2658 E (E.matrixLinearDef_1342 V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expDef_24 (E.matrixLinearDef_1342 V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases Local2.CoreArithmeticNs132.combinatorics_graph_eq_zero_lem_314 hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans det_eq_lem_132⟩

end ArtinDedekindLSeries.SchemesCurvesNs564

end
