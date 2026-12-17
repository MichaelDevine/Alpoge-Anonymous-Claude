import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FinrankSubmoduleNs10

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem sum_le_of_finset_lem_66 (D : AuxNs84 L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (aux_sym_9762 L K)) :
    ∑ Q ∈ S, D Q ≤ D.aux_sym_377 := by
  classical
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end FinrankSubmoduleNs10

theorem aux_lem_31808 : auxDef_10623 := by
  classical
  intro hC h_step_43722 h_step_16885 h_step_43642 h_step_30401 aux_sym_8794 L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.aux_sym_3971
  have hM := hC.aux_sym_7194
  have hfr := (aux_sym_8794 L K X E φ e ζ d s hP).2.1
  have aux_sym_4448 := (aux_sym_8794 L K X E φ e ζ d s hP).2.2.1
  unfold aux_sym_199
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, aux_sym_5944, -⟩ := h_step_43642 L K φ hfo
  have := hC.fld_2430 L K
  obtain ⟨P, h_step_8033⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (aux_sym_47 φ) P = orderOf φ := by
    by_contra hc
    exact h_step_8033 ((aux_sym_5944 P).2 hc)
  have h_step_40416 : FiniteDimensional L (X.R 2 E) := hC.fld_1753 L K _
  have h_step_4081 : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, h_step_54569, h_step_10452⟩ := (h_step_30401 L K P).2 _ h_step_4081
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : aux_sym_9762 L K, Q.aux_decl_218 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have aux_sym_8976 : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, aux_sym_2439, rfl⟩ := (h_step_10452 i).1 hi
    have := (P.aux_iff_lem_967 aux_sym_2439).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have h_step_17529 : O.Nonempty := by
    rw [← Finset.card_pos, h_step_54569]
    exact Nat.pos_of_ne_zero hm
  have h_step_27436 : O.max' h_step_17529 ∈ O := O.max'_mem h_step_17529
  have hcard : (O.card : ℤ) ≤ O.max' h_step_17529 + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' h_step_17529) :=
      fun i hi => Finset.mem_Icc.2 ⟨aux_sym_8976 i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, aux_sym_2439, h_step_49821⟩ := (h_step_10452 _).1 h_step_27436
  have hqW := (Submodule.mem_inf.1 hq).1
  have h_step_38262 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) Q = Q.aux_sym_61 q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 aux_sym_2439]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : aux_sym_9762 L K, (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) (aux_sym_47 φ Q) =
      (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((h_step_43722 L K K X X φ).2.2 Q (aux_sym_47 φ Q) rfl).1 q aux_sym_2439
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [h_step_38262, Algebra.smul_def]
    rw [h2, (aux_sym_47 φ Q).alg_hom_eq_lem_51 hM hC.fld_124 hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have aux_sym_6565 : ∀ i : ℕ, (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) ((aux_sym_47 φ)^[i] P) =
      (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have h_step_21043 : Set.InjOn (fun i => (aux_sym_47 φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (aux_sym_47 φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (aux_sym_47 φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.aux_iff_lem_967 aux_sym_2439).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have h_step_18220 := FinrankSubmoduleNs10.sum_le_of_finset_lem_66 _ hD0 ((Finset.range (orderOf φ)).image fun i => (aux_sym_47 φ)^[i] P)
  rw [AuxNs84.aux_lem_25787, hC.fld_2902 L K q aux_sym_2439, zero_add] at h_step_18220
  have h_step_41976 : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (aux_sym_47 φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [aux_sym_6565 i, hD, h_step_49821]
    omega
  have h_step_10244 := Finset.card_nsmul_le_sum _ _ _ h_step_41976
  rw [Finset.card_image_of_injOn h_step_21043, Finset.card_range, nsmul_eq_mul] at h_step_10244
  have aux_sym_8921 := hP.deg
  zify at hfr aux_sym_8921 ⊢
  nlinarith

end aux_sym_5167.AuxNs6291.AuxNs3879
