import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86
open scoped Classical

namespace MatrixLinearFamilyNs

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem polynomial_rings_eq_lem_1690 (x : Place k F) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single x (1 : ℤ) : SchemesCurvesNs8 k F) = 1 := by
  unfold SchemesCurvesNs8.deg_ne_lem
  rw [Finsupp.sum_single_index rfl]

theorem witt_subspace_le_lem_98 {E : SchemesCurvesNs8 k F} (hE : 0 ≤ E) : 0 ≤ E.deg_ne_lem :=
  Finsupp.sum_nonneg fun x _ => hE x

variable [MatrixLinearNs232 k F]

theorem finrank_le_lem_118 (hC : LinearRecurrenceNs64) (Φ : Frame k F) (D : SchemesCurvesNs8 k F) (x : Place k F) :
    finrank k (matrixDef_200 k D) ≤ finrank k (matrixDef_200 k (D - Finsupp.single x 1)) + 1 := by
  have h1 := hC.val_fld_1850 k F Φ D
  have h2 := hC.val_fld_1850 k F Φ (D - Finsupp.single x 1)
  have hd : SchemesCurvesNs8.deg_ne_lem (D - Finsupp.single x 1) = D.deg_ne_lem - 1 := by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, polynomial_rings_eq_lem_1690]
  have hle : matrixDef_200 k (Φ.K - D) ≤ matrixDef_200 k (Φ.K - (D - Finsupp.single x 1)) := by
    apply artin_galois_le_lem_3462 (k := k) (F := F) hC.val_fld_2362
    intro P
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
    omega
  have := hC.val_fld_3990 k F (Φ.K - (D - Finsupp.single x 1))
  have hm := Submodule.finrank_mono hle
  omega

end

section Family
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω}

def CoreArithmeticNs3170 (C : AbelianHeightsStateNs L F t) (η : ℝ) (E : SchemesCurvesNs8 Ω F) : Prop :=
  ∃ (c : ℝ) (n₀ : ℤ), 0 ≤ c ∧ 2 ≤ n₀ ∧ ∀ n ≥ n₀, n * E.deg_ne_lem * η - c ≤ matrix_linear_le_lem_12 C n 0 - matrix_linear_le_lem_12 C n E ∧
    (0 ≤ η → ∀ a ≥ c, IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n (-E)) a → IsFinrankSubmoduleLePred8 (C.ν n) (C.X.R n 0) a)

omit [MatrixLinearNs232 Ω F] in
theorem submodule_sum_mem_lem (C : AbelianHeightsStateNs L F t) (η : ℝ) : CoreArithmeticNs3170 C η 0 :=
  ⟨0, 2, le_rfl, le_rfl, fun n _ => ⟨by simp [SchemesCurvesNs8.deg_ne_lem], fun _ _ _ h => by simpa using h⟩⟩

theorem matrix_linear_prop_lem_1786 (hC : LinearRecurrenceNs64) (hA : DegStruct10) (h_step_hyp_56582 : FinrankSubmoduleStruct6) (hB : CoreArithmeticValuesNs L t)
    (C : AbelianHeightsStateNs L F t) (h_ne_zero_hyp_2002 : ∀ n ≥ (2 : ℤ), MatrixLinearLocalNs (C.ν n) (C.X.R n 0)) {η h : ℝ} (hh : η ≤ h)
    {E : SchemesCurvesNs8 Ω F} (hE : 0 ≤ E) (x : Place Ω F)
    (artin_galois_eq_lem_3870 : ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ matrix_linear_le_lem_12 C n E - matrix_linear_le_lem_12 C n (E + Finsupp.single x 1))
    (hg : CoreArithmeticNs3170 C η E) : CoreArithmeticNs3170 C η (E + Finsupp.single x 1) := by
  obtain ⟨c, n₀, hc, hn₀, h_exp_le_hyp_114⟩ := hg
  obtain ⟨c', n₁, hs⟩ := artin_galois_eq_lem_3870
  refine ⟨c + max c' 0, max n₀ n₁, by positivity, le_max_of_le_left hn₀, fun n hn => ?_⟩
  have core_arithmetic_le_lem_1142 : n ≥ n₀ := le_trans (le_max_left _ _) hn
  have hn1 : n ≥ n₁ := le_trans (le_max_right _ _) hn
  have hn2 : (2 : ℤ) ≤ n := le_trans hn₀ core_arithmetic_le_lem_1142
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := h_exp_le_hyp_114 n core_arithmetic_le_lem_1142
  have s1 := hs n hn1
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
  have h_eq_hyp_2362 : (n : ℝ) * η ≤ n * h := mul_le_mul_of_nonneg_left hh hnr
  have IsPolyCoeffNatDegLePred6 : SchemesCurvesNs8.deg_ne_lem (E + Finsupp.single x 1) = E.deg_ne_lem + 1 := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690]
  have hm := le_max_left c' 0
  refine ⟨?_, fun hη a ha hN => core_arithmetic_le_lem_2850 hη a (by linarith [le_max_right c' 0]) ?_⟩
  · rw [IsPolyCoeffNatDegLePred6]
    push_cast
    nlinarith
  ·
    set D : SchemesCurvesNs8 Ω F := n • C.X.K + -E with hD
    have hW : C.X.R n (-E) = matrixDef_200 Ω D := rfl
    have hW' : C.X.R n (-(E + Finsupp.single x 1)) = matrixDef_200 Ω (D - Finsupp.single x 1) := by
      simp only [Frame.R, hD]
      congr 1
      abel
    rw [hW'] at hN
    rw [hW]
    have hle : matrixDef_200 Ω (D - Finsupp.single x 1) ≤ matrixDef_200 Ω D := by
      apply artin_galois_le_lem_3462 (k := Ω) (F := F) hC.val_fld_2362
      intro P
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      have : 0 ≤ (Finsupp.single x (1 : ℤ)) P := Finsupp.single_nonneg.mpr zero_le_one P
      omega
    have h_le_hyp_10054 : matrixDef_200 Ω D ≤ C.X.R n 0 := by
      apply artin_galois_le_lem_3462 (k := Ω) (F := F) hC.val_fld_2362
      intro P
      simp only [hD, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, add_zero]
      have := hE P
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hr := finrank_le_lem_118 hC C.X D x
    have hfin : FiniteDimensional Ω (matrixDef_200 Ω D) := hC.val_fld_3990 Ω F D
    have hm' := Submodule.finrank_mono hle
    by_cases heq : finrank Ω (matrixDef_200 Ω (D - Finsupp.single x 1)) = finrank Ω (matrixDef_200 Ω D)
    · rwa [Submodule.eq_of_le_of_finrank_eq hle heq] at hN
    · have combinatoricsGraphDef_90 := (hA.degree L Ω t hB F F F).sub (C.ν n) _ _ (h_ne_zero_hyp_2002 n hn2) h_le_hyp_10054
      refine (h_step_hyp_56582 L Ω t hB F (C.ν n) _ a combinatoricsGraphDef_90).2.2.1 _ hle (by omega) hN ?_
      have s2 : -c' ≤ matrix_linear_le_lem_12 C n E - matrix_linear_le_lem_12 C n (E + Finsupp.single x 1) := by nlinarith
      have e1 : matrix_linear_le_lem_12 C n E = submoduleDef_78 (C.ν n) (matrixDef_200 Ω D) := rfl
      have e2 : matrix_linear_le_lem_12 C n (E + Finsupp.single x 1) = submoduleDef_78 (C.ν n) (matrixDef_200 Ω (D - Finsupp.single x 1)) := by
        rw [← hW']
        rfl
      rw [e1, e2] at s2
      linarith

end Family

theorem deg_le_lem_4 {k F : Type} [Field k] [Field F] [Algebra k F] {E : SchemesCurvesNs8 k F} (hE : 0 ≤ E)
    (x : Place k F) : E x ≤ E.deg_ne_lem := by
  by_cases hx : x ∈ E.support
  · exact Finset.single_le_sum (f := fun y => E y) (fun y _ => hE y) hx
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact witt_subspace_le_lem_98 hE

theorem abelian_heights_prop_of_norm_lem {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
    {t : Ω} (hC : LinearRecurrenceNs64) (hA : DegStruct10) (h_step_hyp_56582 : FinrankSubmoduleStruct6) (hB : CoreArithmeticValuesNs L t) (C : AbelianHeightsStateNs L F t)
    (h_ne_zero_hyp_2002 : ∀ n ≥ (2 : ℤ), MatrixLinearLocalNs (C.ν n) (C.X.R n 0)) {η : ℝ} (hη : ∀ x h, IsMatrixLinearExistsPred68 C x h → η ≤ h)
    (h_le_hyp_12802 : ∀ x, ∃ h, IsMatrixLinearExistsPred68 C x h)
    (h_step_hyp_56438 : ∀ x h, IsMatrixLinearExistsPred68 C x h → ∀ E ≥ (0 : SchemesCurvesNs8 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀,
      n * h - c ≤ matrix_linear_le_lem_12 C n E - matrix_linear_le_lem_12 C n (E + Finsupp.single x 1)) :
    ∀ E ≥ (0 : SchemesCurvesNs8 Ω F), CoreArithmeticNs3170 C η E := by
  suffices H : ∀ m : ℕ, ∀ E : SchemesCurvesNs8 Ω F, 0 ≤ E → E.deg_ne_lem = m → CoreArithmeticNs3170 C η E by
    intro E hE
    exact H E.deg_ne_lem.toNat E hE (by have := witt_subspace_le_lem_98 hE; omega)
  intro m
  induction m with
  | zero =>
    intro E hE hd
    have h0 : E = 0 := by
      ext x
      have := deg_le_lem_4 hE x
      have := hE x
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      push_cast at hd
      omega
    rw [h0]
    exact submodule_sum_mem_lem C η
  | succ m ih =>
    intro E hE hd
    have coeff_ne_zero_of_val_lem : E ≠ 0 := by
      rintro rfl
      simp [SchemesCurvesNs8.deg_ne_lem] at hd
      omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr coeff_ne_zero_of_val_lem
    have hpos : 0 < E x := lt_of_le_of_ne (hE x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have h_step_hyp_40588 : 0 ≤ E - Finsupp.single x 1 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.single_eq_of_ne hy, sub_zero]
        exact hE y
    have hd₀ : SchemesCurvesNs8.deg_ne_lem (E - Finsupp.single x 1) = m := by
      rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, polynomial_rings_eq_lem_1690, hd]
      push_cast
      ring
    obtain ⟨h, hh⟩ := h_le_hyp_12802 x
    have := matrix_linear_prop_lem_1786 hC hA h_step_hyp_56582 hB C h_ne_zero_hyp_2002 (hη x h hh) h_step_hyp_40588 x (h_step_hyp_56438 x h hh _ h_step_hyp_40588) (ih _ h_step_hyp_40588 hd₀)
    rwa [sub_add_cancel] at this

end MatrixLinearFamilyNs

theorem MatrixLinearNs2528 : IsArtinGaloisEqPred1182 := by
  intro hC hA h_ne_zero_hyp_2002 h_step_hyp_56582 h_le_hyp_12802 h_step_hyp_56438 L Ω F _ _ _ _ _ _ t hB hg C η hη E hE
  obtain ⟨c, n₀, -, -, h⟩ := MatrixLinearFamilyNs.abelian_heights_prop_of_norm_lem hC hA h_step_hyp_56582 hB C (fun n hn => (h_ne_zero_hyp_2002 L Ω F t hB hg C n hn).1) hη
    (h_le_hyp_12802 L Ω F t hB hg C) (h_step_hyp_56438 L Ω F t hB hg C) E hE
  exact ⟨c, n₀, h⟩

end Arithmetic2.CoreArithmeticNs3662.Height
