import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MatrixLinearNs1512

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem sum_le_lem_884 (D : SchemesCurvesNs8 L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (Place L K)) :
    ∑ Q ∈ S, D Q ≤ D.deg_ne_lem := by
  classical
  unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end MatrixLinearNs1512

theorem matrix_linear_eq_lem_13372 : IsMatrixLinearEqPred1498 := by
  classical
  intro hC h_mem_hyp_3354 h_step_hyp_19088 h_le_hyp_12138 h_step_hyp_34482 zmodDef_324 L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.val_fld_2362
  have hM := hC.val_eq_lem_308
  have hfr := (zmodDef_324 L K X E φ e ζ d s hP).2.1
  have matrix_linear_eq_lem_5466 := (zmodDef_324 L K X E φ e ζ d s hP).2.2.1
  unfold sumDef_10
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, IsConvexMeasureExistsPred82, -⟩ := h_le_hyp_12138 L K φ hfo
  have := hC.val_fld_5518 L K
  obtain ⟨P, h_le_hyp_2190⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (arithmeticAction φ) P = orderOf φ := by
    by_contra hc
    exact h_le_hyp_2190 ((IsConvexMeasureExistsPred82 P).2 hc)
  have h_eq_hyp_7034 : FiniteDimensional L (X.R 2 E) := hC.val_fld_3990 L K _
  have h_step_hyp_4658 : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, h_step_hyp_61662, h_submodule_mem_hyp_12⟩ := (h_step_hyp_34482 L K P).2 _ h_step_hyp_4658
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place L K, Q.suppSumProdDef (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, polynomial_rings_eq_lem_1442, rfl⟩ := (h_submodule_mem_hyp_12 i).1 hi
    have := (P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have h_step_hyp_19804 : O.Nonempty := by
    rw [← Finset.card_pos, h_step_hyp_61662]
    exact Nat.pos_of_ne_zero hm
  have h_mem_hyp_2116 : O.max' h_step_hyp_19804 ∈ O := O.max'_mem h_step_hyp_19804
  have hcard : (O.card : ℤ) ≤ O.max' h_step_hyp_19804 + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' h_step_hyp_19804) :=
      fun i hi => Finset.mem_Icc.2 ⟨polynomial_rings_le_of_mvpoly_poly_lem_152 i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, polynomial_rings_eq_lem_1442, h_step_hyp_56282⟩ := (h_submodule_mem_hyp_12 _).1 h_mem_hyp_2116
  have hqW := (Submodule.mem_inf.1 hq).1
  have h_step_hyp_43328 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) Q = Q.nat_deg_exists_lem q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 polynomial_rings_eq_lem_1442]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : Place L K, (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) (arithmeticAction φ Q) =
      (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((h_mem_hyp_3354 L K K X X φ).2.2 Q (arithmeticAction φ Q) rfl).1 q polynomial_rings_eq_lem_1442
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [h_step_hyp_43328, Algebra.smul_def]
    rw [h2, (arithmeticAction φ Q).matrix_linear_eq_lem_1704 hM hC.val_fld_270 hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have core_arithmetic_le_of_exp_norm_lem : ∀ i : ℕ, (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) ((arithmeticAction φ)^[i] P) =
      (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have h_eq_hyp_3710 : Set.InjOn (fun i => (arithmeticAction φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (arithmeticAction φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (arithmeticAction φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have h_sum_hyp_90 := MatrixLinearNs1512.sum_le_lem_884 _ hD0 ((Finset.range (orderOf φ)).image fun i => (arithmeticAction φ)^[i] P)
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 L K q polynomial_rings_eq_lem_1442, zero_add] at h_sum_hyp_90
  have h_lt_hyp_1750 : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (arithmeticAction φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (core_arithmetic_eq_lem_300 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [core_arithmetic_le_of_exp_norm_lem i, hD, h_step_hyp_56282]
    omega
  have h_eq_hyp_1790 := Finset.card_nsmul_le_sum _ _ _ h_lt_hyp_1750
  rw [Finset.card_image_of_injOn h_eq_hyp_3710, Finset.card_range, nsmul_eq_mul] at h_eq_hyp_1790
  have IsPolyCoeffNatDegLePred6 := hP.deg
  zify at hfr IsPolyCoeffNatDegLePred6 ⊢
  nlinarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
