import Proofs.CoreArithmetic.PositivityCoreArithmetic2646
import Proofs.AbelianHeights.PositivityAbelianHeightsEq
import Proofs.CombinatoricsGraph.PositivityExpLe622
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphEq
import Proofs.ArtinGalois.PositivityNatDegEq
import Proofs.CoreArithmetic.PositivityMatrixLinear1300
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphInj
import Proofs.CoreArithmetic.PositivityNatDegSum

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem combinatorics_graph_prop_lem_712 (h_step_hyp_26658 : IsInjNeZeroPred4) (h_step_hyp_58228 : IsNatDegSumExistsPred2)
    {B N : ℕ → ℕ → ℕ} (hF : IsFinrankCoeffExistsPred8 B) (hS : SignThresholdWith N) :
    IsCoreArithmeticLePred106 (coreArithmeticDef_1884 B N) := by
  intro k H a u hu r hr s β Q sumDef_264 hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := sumDef_264.2.2.2 m
    rw [expPolySum, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (skolemPeriod k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, IsPolyCoeffNatDegLePred6, hτ, polynomial_rings_eq_lem_148⟩ := hF k H a u hu
  obtain ⟨t, h_eq_hyp_2962, IsContExistsPred12, IsSchemesCurvesEqPred226, hD0, h_step_hyp_52604, h_log_hyp_264, hQb, h_step_hyp_12510⟩ := polynomial_rings_eq_lem_148 r hr
  obtain ⟨h_card_hyp_132, -, -⟩ := h_step_hyp_58228 k H a u hu r hr s β Q sumDef_264
  have h_step_hyp_10114 : ∀ i, ∃ j, σ (h_eq_hyp_2962 j) = β i ∧ C (σ IsSchemesCurvesEqPred226)⁻¹ * (IsContExistsPred12 j).map σ = Q i := fun i =>
    combinatorics_graph_exists_of_inj_lem h_step_hyp_26658 sumDef_264.1 sumDef_264.2.1 sumDef_264.2.2.1 h_step_hyp_12510.1 h_step_hyp_12510.2.1
      (fun m => (sumDef_264.2.2.2 m).symm.trans (h_step_hyp_12510.2.2.2 m)) i
  choose f h_lt_hyp_1162 h_mem_hyp_2654 using h_step_hyp_10114
  have h_eq_hyp_7622 : ∀ x : K, IsNormLePred10 (B k H) x → wittSubspaceDef_416 x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : IsNormLePred10 ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := witt_subspace_eq_lem_1016 K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : wittSubspaceDef_416 x = formHeight ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, wittSubspaceDef_416 (x * y) ≤ wittSubspaceDef_416 x + wittSubspaceDef_416 y :=
    fun x y => (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K x y).1
  have hinv : ∀ x : K, wittSubspaceDef_416 x⁻¹ = wittSubspaceDef_416 x := fun x => by
    simpa using log_height_eq_lem_18 abelian_heights_eq_lem_248 K x (-1)
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨h_step_hyp_62296, h_step_hyp_31946⟩ : ∃ h_step_hyp_62296 : Fin s → K, h_step_hyp_62296 = fun i => h_eq_hyp_2962 (f i) := ⟨_, rfl⟩
  obtain ⟨MatrixLinearSpanNs2, hPK⟩ : ∃ MatrixLinearSpanNs2 : Fin s → K[X], MatrixLinearSpanNs2 = fun i => C IsSchemesCurvesEqPred226⁻¹ * IsContExistsPred12 (f i) := ⟨_, rfl⟩
  have h_step_hyp_62212 : (fun i => σ (h_step_hyp_62296 i)) = β := funext fun i => by rw [h_step_hyp_31946]; exact h_lt_hyp_1162 i
  have h_step_hyp_49362 : (fun i => (MatrixLinearSpanNs2 i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact h_mem_hyp_2654 i
  have hα0 : ∀ i, h_step_hyp_62296 i ≠ 0 := fun i h0 => sumDef_264.2.1 i (by
    have h1 : σ (h_step_hyp_62296 i) = β i := congrFun h_step_hyp_62212 i
    rw [← h1, h0, map_zero])
  have h_log_height_hyp_10 : ∀ i, wittSubspaceDef_416 (h_step_hyp_62296 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_eq_hyp_7622 _ (h_log_hyp_264 (f i))
    rw [h_step_hyp_31946]; push_cast; linarith
  have h_step_hyp_40060 : ∀ i j, wittSubspaceDef_416 ((MatrixLinearSpanNs2 i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul IsSchemesCurvesEqPred226⁻¹ ((IsContExistsPred12 (f i)).coeff j)
    rw [hinv] at h1
    have h2 := h_eq_hyp_7622 _ (hQb (f i) j)
    have h3 := h_eq_hyp_7622 _ h_step_hyp_52604
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_coeff_mem_hyp_6 : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have h_mem_hyp_1110 : (Finset.univ.sup fun i => (MatrixLinearSpanNs2 i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (MatrixLinearSpanNs2 i).natDegree = (Q i).natDegree := by
      rw [← congrFun h_step_hyp_49362 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact h_coeff_mem_hyp_6 i
  obtain ⟨L, c, E, y, h_le_hyp_4022, -, -, h_abs_le_hyp_220, hch, h_step_hyp_47460, h_eq_hyp_6764, -, hpos, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
    finrank_abs_exists_of_coeff_lem σ τ hτ s (2 * B k H) h_step_hyp_62296 MatrixLinearSpanNs2 hα0 h_log_height_hyp_10 h_step_hyp_40060
  rw [h_step_hyp_62212, h_step_hyp_49362] at hpos matrix_linear_eq_of_mvpoly_poly_lem_12
  set d := Module.finrank ℚ K with hd
  set D₀ := linearRecurrenceDef_158 s (linearRecurrenceDef_194 s d (2 * (2 * B k H) * torsionBound d)) with h_eq_hyp_3386
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2 with h_step_hyp_17194
  set X₀ := IsFinrankCoeffNatDegNePred d s (2 * s) D₀ k hc with h_step_hyp_40824
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, IsNormEqPred z →
      0 ≤ (sumDef_626 (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine linear_recurrence_prop_of_abs_lem D₀ (c r' ε) E h_abs_le_hyp_220 σ (h_eq_hyp_6764 r' ε)
      (fun x' hx' => core_arithmetic_ne_zero_of_finrank_coeff_lem σ D₀ k hc (c r' ε) E h_abs_le_hyp_220
        (fun i => (h_step_hyp_47460 r' ε i).trans h_mem_hyp_1110) (hch r' ε hr' hε) hx') (matrix_linear_eq_of_mvpoly_poly_lem_12 hstab r' ε) hx hz
  have h_lt_hyp_744 : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ coreArithmeticDef_2646 k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => IsFinrankCoeffNatDegNePred d s (2 * s)
          (linearRecurrenceDef_158 s (linearRecurrenceDef_194 s d (2 * (2 * B k H) * torsionBound d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          IsFinrankCoeffNatDegNePred d n (2 * n)
            (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d (2 * (2 * B k H) * torsionBound d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : coreArithmeticDef_2646 k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ dominantPart β Q m m := by
    have h_exists_hyp_268 : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ h_le_hyp_4022) (Nat.mod_lt _ (by norm_num)) (m : ℝ) h_lt_hyp_744)
    rwa [h_exists_hyp_268] at h1
  have h_eq_hyp_1912 : N k H ≤ m := (le_max_left _ _).trans hm
  have h_lt_hyp_1972 := hS k H a u hu r hr s β Q sumDef_264 hs0 m h_eq_hyp_1912
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (skolemPeriod k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem combinatorics_graph_eq_lem_742 : IsComputableExistsPred24 := by
  have h_step_hyp_58228 : IsNatDegSumExistsPred2 := core_arithmetic_eq_lem_9380 nat_deg_sum_eq_lem_4 combinatorics_graph_eq_lem_1928
  obtain ⟨B, hBc, hB⟩ := artin_galois_eq_lem_7912
  obtain ⟨N, h_le_hyp_4490, hN⟩ := combinatorics_graph_prop_lem_94 h_step_hyp_58228 artin_galois_eq_lem_7912
  exact ⟨coreArithmeticDef_1884 B N, computable_prop_lem_116 hBc h_le_hyp_4490,
    combinatorics_graph_prop_lem_712 nat_deg_sum_eq_lem_4 h_step_hyp_58228 hB hN⟩

end Arithmetic2.Roth.Positivity
