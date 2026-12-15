module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart3
public import Proofs.CombinatoricsGraph.CurveReductionCardCardAbsLe

@[expose] public section

noncomputable section

open Polynomial
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

private theorem coeff_norm_le_lem_12 {Q : ℂ[X]} {M A : ℝ} {x y : ℂ} (hQ : ∀ n, ‖Q.coeff n‖ ≤ M)
    (hy : ‖y‖ ≤ 1) (hA : ‖(x - y)⁻¹‖ ≤ A) (n : ℕ) :
    ‖(Lagrange.basisDivisor x y * Q).coeff n‖ ≤ 2 * A * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hQ 0)
  have h_ne_zero_hyp_1368 : 0 ≤ A := (norm_nonneg _).trans hA
  have hX : ‖(X * Q).coeff n‖ ≤ M := by
    rcases n with _ | n
    · simpa [coeff_X_mul_zero] using hM
    · rw [coeff_X_mul]; exact hQ n
  have hC : ‖y * Q.coeff n‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul hy (hQ n) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have matrixLinearDef_1242 : ‖((X - C y) * Q).coeff n‖ ≤ 2 * M := by
    rw [sub_mul, coeff_sub, coeff_C_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Lagrange.basisDivisor, mul_assoc, coeff_C_mul, norm_mul]
  calc ‖(x - y)⁻¹‖ * ‖((X - C y) * Q).coeff n‖ ≤ A * (2 * M) :=
        mul_le_mul hA matrixLinearDef_1242 (norm_nonneg _) h_ne_zero_hyp_1368
    _ = 2 * A * M := by ring

private theorem card_coeff_norm_le_lem_4 {D j : ℕ} (hj : j ≤ D) (t : Finset ℕ)
    (ht : ∀ k ∈ t, k ≤ D ∧ k ≠ j) (n : ℕ) :
    ‖(∏ k ∈ t, Lagrange.basisDivisor (coreArithmeticDef_22 j) (coreArithmeticDef_22 k)).coeff n‖ ≤ (8 * ((D : ℝ) + 1) ^ 2) ^ t.card := by
  induction t using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    have hat := ht a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    refine (coeff_norm_le_lem_12 (fun m => ih (fun k hk => ht k (Finset.mem_insert_of_mem hk)) m)
      (norm_le_lem_874 a) (norm_le_lem_1210 hj hat.1 hat.2.symm) n).trans (le_of_eq ?_)
    ring

theorem coeff_norm_le_lem_10 (D : ℕ) : IsCoeffNormSumLePred D ≤ 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
  have hb : ∀ j ∈ Finset.range (D + 1), ∀ i,
      ‖(Lagrange.basis (Finset.range (D + 1)) coreArithmeticDef_22 j).coeff i‖ ≤ (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
    intro j hj i
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have key := card_coeff_norm_le_lem_4 hj' ((Finset.range (D + 1)).erase j)
      (fun k hk => ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)),
        Finset.ne_of_mem_erase hk⟩) i
    rwa [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel] at key
  rw [IsCoeffNormSumLePred]
  calc 1 + ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
        ‖(Lagrange.basis (Finset.range (D + 1)) coreArithmeticDef_22 j).coeff i‖
      ≤ 1 + ∑ _j ∈ Finset.range (D + 1), ∑ _i ∈ Finset.range (D + 1), (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        gcongr with j hj i _
        exact hb j hj i
    _ = 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem combinatorics_graph_le_lem_152 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b D : ℕ} (hD : D ≤ G^[i] b) :
    IsCoeffNormSumLePred D ≤ (G^[i + 10] b : ℕ) := by
  have h1 : D + 1 ≤ G^[i + 1] b := hG.combinatorics_graph_le_lem_26 hD
  have h2 : (D + 1) * (D + 1) ≤ G^[i + 2] b := hG.tensor_liouville_le_lem_8 h1 h1
  have h_dvd_hyp_98 : 8 ≤ G^[i + 2] b := hG.combinatorics_graph_le_lem_30 (by norm_num)
  have h3 : 8 * ((D + 1) * (D + 1)) ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 h_dvd_hyp_98 h2
  have h4 : (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 4] b := hG.artin_galois_le_of_nat_deg_lem h3 (hG.up hD (by omega))
  have h5 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 5] b :=
    hG.tensor_liouville_le_lem_8 (hG.up h2 (by omega)) h4
  have core_arithmetic_eq_lem_23628 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 ≤ G^[i + 10] b :=
    hG.up (hG.combinatorics_graph_le_lem_26 h5) (by omega)
  refine (coeff_norm_le_lem_10 D).trans ?_
  calc 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D
      = (((D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (G^[i + 10] b : ℕ) := Nat.cast_le.mpr core_arithmetic_eq_lem_23628

end Arithmetic2.CurveReduction
