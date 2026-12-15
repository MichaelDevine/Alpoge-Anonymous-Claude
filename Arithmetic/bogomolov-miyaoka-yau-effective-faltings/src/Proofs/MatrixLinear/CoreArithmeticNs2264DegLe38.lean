import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MatrixLinearNs2550

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem deg_le_lem_38 (D : SchemesCurvesNs8 L K) (h : ∀ Q, 0 ≤ D Q) (P : Place L K) : D P ≤ D.deg_ne_lem := by
  classical
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem matrix_linear_exists_lem_456 (hC : LinearRecurrenceNs64) (D : SchemesCurvesNs8 L K) (P : Place L K) (h : 2 * (genus L K : ℤ) ≤ D.deg_ne_lem) :
    ∃ q ∈ matrixDef_200 L D, q ≠ 0 ∧ P.nat_deg_exists_lem q = -(D P) := by
  have hI := hC.val_fld_2362
  have hnb := hC.val_fld_6142 L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : matrixDef_200 L (D - Finsupp.single P 1) < matrixDef_200 L D := by
    refine lt_of_le_of_ne (artin_galois_le_lem_3462 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra coeff_ne_zero_of_val_lem
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm coeff_ne_zero_of_val_lem), sub_zero]
  rw [hQP] at hQ
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_eq_hyp_4868 : P.nat_deg_exists_lem q < -((D - Finsupp.single P 1 : SchemesCurvesNs8 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have IsSumExistsPred28 := (P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_eq_hyp_4868
  exact ⟨q, hqm, polynomial_rings_eq_lem_1442, by omega⟩

end MatrixLinearNs2550

theorem matrix_linear_eq_lem_10108 : IsMatrixLinearEqPred1848 := by
  classical
  intro hC h_step_hyp_34482 zmodDef_324 L K _ _ _ _ X E φ e ζ d s hP P h_step_hyp_12922
  have hI := hC.val_fld_2362
  have hM := hC.val_eq_lem_308
  have hfr := (zmodDef_324 L K X E φ e ζ d s hP).2.1
  have matrix_linear_eq_lem_5466 := (zmodDef_324 L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.val_fld_3990 L K _
  obtain ⟨O', h_step_hyp_21896, h_step_hyp_8430⟩ := (h_step_hyp_34482 L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place L K, Q.suppSumProdDef (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.nat_deg_exists_lem q + 2 * X.K P + 2 := by
    intro q hq polynomial_rings_eq_lem_1442
    have := (P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_step_hyp_12922] at this
    omega
  have h_step_hyp_3812 : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.nat_deg_exists_lem q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, polynomial_rings_eq_lem_1442, rfl⟩ := (h_step_hyp_8430 j).1 hj
      exact ⟨q, hq, polynomial_rings_eq_lem_1442, (Int.toNat_of_nonneg (by linarith [hpos q hq polynomial_rings_eq_lem_1442])).symm⟩
    · rintro ⟨q, hq, polynomial_rings_eq_lem_1442, matrix_linear_lt_lem_254⟩
      exact ⟨P.nat_deg_exists_lem q, (h_step_hyp_8430 _).2 ⟨q, hq, polynomial_rings_eq_lem_1442, rfl⟩, by rw [matrix_linear_lt_lem_254]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, rfl⟩ := (h_step_hyp_8430 a).1 ha
    obtain ⟨q', hq', h_step_hyp_23164, rfl⟩ := (h_step_hyp_8430 b).1 hb
    have h1 := hpos q hq polynomial_rings_eq_lem_1442
    have h2 := hpos q' hq' h_step_hyp_23164
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.nat_deg_exists_lem q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.nat_deg_exists_lem q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (h_step_hyp_3812 j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, h_step_hyp_21896, hfr]
  · intro n hn
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, matrix_linear_lt_lem_254⟩ := (h_step_hyp_3812 n).1 hn
    have h1 := hpos q hq polynomial_rings_eq_lem_1442
    have log_height_le_lem_26 := hC.val_fld_6542 L K q polynomial_rings_eq_lem_1442
    have hle := MatrixLinearNs2550.deg_le_lem_38 (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 polynomial_rings_eq_lem_1442]
        linarith) P
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, log_height_le_lem_26, zero_add, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 polynomial_rings_eq_lem_1442] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_step_hyp_12922] at hle
    constructor <;> omega
  · intro j hj1 h_lt_hyp_170
    rw [h_step_hyp_3812]
    have hs1 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (1 : ℤ) : SchemesCurvesNs8 L K) = 1 := by simp [SchemesCurvesNs8.deg_ne_lem]
    have h_le_hyp_6498 := hP.deg
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, h_step_hyp_56282⟩ := MatrixLinearNs2550.matrix_linear_exists_lem_456 hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.matrix_linear_le_lem_708, hs1]; omega)
    refine ⟨q, ?_, polynomial_rings_eq_lem_1442, ?_⟩
    · refine artin_galois_le_lem_3462 hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [h_step_hyp_56282]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, h_step_hyp_12922]
      ring
  · intro hg1
    rw [h_step_hyp_3812]
    have h0 : (matrixDef_200 L (0 : SchemesCurvesNs8 L K)) ≠ ⊥ := by
      intro h
      have := matrix_linear_mem_lem_2804 (F := K) hI hC.val_fld_270 (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : matrixDef_200 L X.K ≠ ⊥ := by
      intro h
      have h_eq_hyp_1778 := hC.val_fld_1850 L K X 0
      rw [sub_zero, h, hg1] at h_eq_hyp_1778
      simp [SchemesCurvesNs8.deg_ne_lem] at h_eq_hyp_1778
      have := hC.val_fld_3990 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 h_eq_hyp_1778)
    obtain ⟨ω, hω, h_step_hyp_2520⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have h_step_hyp_53276 := (hI L K X.K ω).1 hω
    have log_height_le_lem_26 := hC.val_fld_6542 L K ω h_step_hyp_2520
    have hle := MatrixLinearNs2550.deg_le_lem_38 (core_arithmetic_eq_lem_300 L ω + X.K) (fun Q => by
        have := (Q.matrix_linear_iff_lem_570 h_step_hyp_2520).1 (h_step_hyp_53276 Q)
        rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 h_step_hyp_2520]
        linarith) P
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, log_height_le_lem_26, zero_add, hC.val_fld_2456 L K X, hg1, Finsupp.add_apply,
      supp_eq_lem hC.val_fld_6160 h_step_hyp_2520] at hle
    have h_eq_hyp_7958 := (P.matrix_linear_iff_lem_570 h_step_hyp_2520).1 (h_step_hyp_53276 P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ h_step_hyp_2520, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.matrix_linear_iff_lem_570 (pow_ne_zero _ h_step_hyp_2520), Q.artin_galois_eq_lem_18 hM h_step_hyp_2520]
      have := (Q.matrix_linear_iff_lem_570 h_step_hyp_2520).1 (h_step_hyp_53276 Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.artin_galois_eq_lem_18 hM h_step_hyp_2520]
      push_cast at hle ⊢
      linarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
