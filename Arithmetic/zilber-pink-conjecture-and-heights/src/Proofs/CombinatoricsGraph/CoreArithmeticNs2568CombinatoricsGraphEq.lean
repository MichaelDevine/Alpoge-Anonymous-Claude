import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe1148
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open Polynomial
section h_step_hyp_28330
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : MatrixMatrixSumStruct n)
variable [CharZero K]
end h_step_hyp_28330
theorem combinatorics_graph_eq_lem_3750 [PureShimuraBounds.T.Sc] : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26 := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨mvpoly_poly_eq_lem_1986, hinv⟩ := matrix_linear_ne_zero_lem_576 v L ok
  have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ b := by linarith
  have hA : MatrixLinearNs2280 v b (ad L K h) := matrix_eq_lem_2074 v L matrix_linear_eq_lem_4104 hb
  refine ⟨aeval (ad L K h) (sumProdDef_8 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [sumProdDef_8, map_sum]
    refine Finset.sum_induction _ (MatrixLinearNs2280 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg matrix_linear_eq_lem_4104])
      fun i hi => ?_
    have h_mem_hyp_3908 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_mem_hyp_3908, Int.card_Icc]; omega
    have := card_prod_mem_lem_16 v (mul_nonneg matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have h_le_hyp_2860 := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have h_eq_hyp_1688 := Finset.mem_Icc.1 h_mem_hyp_3908
      exact matrix_linear_prop_lem_1380 v mvpoly_poly_eq_lem_1986 hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [matrix_linear_eq_lem_10940 hy', matrix_linear_mem_lem_292 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := matrix_linear_eq_zero_lem_666 L hz (by simpa using hI) hy
      subst this; simp
end PureShimura.CoreArithmeticNs2568
