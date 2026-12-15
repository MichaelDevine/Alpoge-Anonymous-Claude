import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.Height.MatrixLinearNs2540

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
theorem polynomial_rings_eq_lem_1690 (P : Place k F) (n : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n) = n := by
  simp [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index]

theorem artin_galois_eq_lem_1070 (hC : LinearRecurrenceNs64) {E : SchemesCurvesNs8 k F} {f g : F} {P : Place k F} (hf : f ∈ matrixDef_200 k E)
    (hg : P.nat_deg_exists_lem g = E P) : P.suppSumProdDef 0 (f * g) := by
  have h1 := (hC.val_fld_2362 k F E f).mp hf P
  have h2 : P.suppSumProdDef (E P) g := Or.inr hg.ge
  have := P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h1 h2
  rwa [neg_add_cancel] at this

theorem artin_galois_exists_of_deg_lem (hC : LinearRecurrenceNs64) (E : SchemesCurvesNs8 k F) (hg : genus k F = 0) (hE : E.deg_ne_lem = 0) :
    ∃ s ∈ matrixDef_200 k E, s ≠ 0 ∧ ∀ P : Place k F, P.nat_deg_exists_lem s = -E P := by
  have h1 := hC.val_fld_3828 k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have coeff_ne_zero_of_val_lem : matrixDef_200 k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.val_fld_1184 k F (E - Finsupp.single P 1) (by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hE, polynomial_rings_eq_lem_1690]; norm_num)
  have hsP : s ∉ matrixDef_200 k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.val_fld_2362] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.matrix_linear_iff_lem_570 hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.nat_deg_exists_lem s) := fun h => hQ ((Q.matrix_linear_iff_lem_570 hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem supp_exists_lem_28 (hC : LinearRecurrenceNs64) (E B : SchemesCurvesNs8 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (IsPolyCoeffNatDegLePred6 : 2 * (genus k F : ℤ) ≤ (E - B).deg_ne_lem + 1) (P : Place k F) (hP : P ∈ B.support) :
    ∃ f ∈ matrixDef_200 k E, f ≠ 0 ∧ P.nat_deg_exists_lem f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.suppSumProdDef (-(E Q) + 1) f := by
  have hnb := hC.val_fld_6142 k F (E - B + Finsupp.single P 1) P (by rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690]; exact IsPolyCoeffNatDegLePred6)
  rw [add_sub_cancel_right] at hnb
  have hle : matrixDef_200 k (E - B) ≤ matrixDef_200 k (E - B + Finsupp.single P 1) :=
    artin_galois_le_lem_3462 hC.val_fld_2362 (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : matrixDef_200 k (E - B) < matrixDef_200 k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have h_step_hyp_40716 := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.val_fld_2362] at hf hf'
  push Not at hf'
  obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604⟩ := hf'
  have h_step_hyp_3408 : CoreArithmeticNs3418 = P := by
    by_contra coeff_ne_zero_of_val_lem
    exact h_ne_zero_hyp_604 (by simpa [Finsupp.single_apply, Ne.symm coeff_ne_zero_of_val_lem] using hf CoreArithmeticNs3418)
  subst h_step_hyp_3408
  have a := (CoreArithmeticNs3418.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp (hf CoreArithmeticNs3418)
  have b : ¬ (-(E CoreArithmeticNs3418 - B CoreArithmeticNs3418) ≤ CoreArithmeticNs3418.nat_deg_exists_lem f) := fun h => h_ne_zero_hyp_604 ((CoreArithmeticNs3418.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, h_step_hyp_40716] at a b
  refine ⟨f, ?_, core_arithmetic_eq_zero_lem_46, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.val_fld_2362]
    intro Q
    refine Q.sum_mem_lem_1812 ?_ (hf Q)
    by_cases hQP : Q = CoreArithmeticNs3418
    · subst hQP; simp [h_step_hyp_40716]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.sum_mem_lem_1812 (by omega) h

theorem artin_galois_eq_zero_lem_6 (hC : LinearRecurrenceNs64) (P : Place k F) : P.val (0 : F) = 0 := by
  simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (0 : k)

theorem supp_exists_lem_44 (hC : LinearRecurrenceNs64) (E B : SchemesCurvesNs8 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (IsPolyCoeffNatDegLePred6 : 2 * (genus k F : ℤ) ≤ (E - B).deg_ne_lem + 1) (g : Place k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.nat_deg_exists_lem (g P) = E P) (c : Place k F → k) :
    ∃ f ∈ matrixDef_200 k E, ∀ P ∈ B.support, P.suppSumProdDef 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ matrixDef_200 k E, f ≠ 0 ∧ P.nat_deg_exists_lem f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.suppSumProdDef (-(E Q) + 1) f := fun P hP => supp_exists_lem_28 hC E B hB IsPolyCoeffNatDegLePred6 P hP
  choose! e he using hb
  have hM := hC.val_eq_lem_308
  have hA := hC.artinGaloisDef_482
  have hunit : ∀ P ∈ B.support, P.nat_deg_exists_lem (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have witt_subspace_eq_zero_lem_174 : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.suppSumProdDef 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.matrix_linear_le_lem_176 hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.suppSumProdDef (E Q) (g Q))
    exact Q.sum_mem_lem_1812 (by omega) this
  set a : Place k F → k := fun P => P.val (e P * g P) with h_step_hyp_7092
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.core_arithmetic_iff_lem_16 hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.suppSumProdDef 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.sum_mem_lem_1008 hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.matrix_linear_le_lem_176 hM (Q.artin_galois_eq_lem_1500 hC.val_fld_270 (c P * (a P)⁻¹)) (witt_subspace_eq_zero_lem_174 P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.matrix_linear_le_lem_176 hM (Q.artin_galois_eq_lem_1500 hC.val_fld_270 (c Q * (a Q)⁻¹))
        (Q.core_arithmetic_eq_lem_11278 hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.matrix_linear_eq_lem_226 hM hA hC.val_fld_270 hC.val_fld_4816 key⟩
  have h2 := hA k F Q 0 _ _ (Q.sum_mem_lem_1812 (by norm_num) key) (Q.artin_galois_eq_lem_1500 hC.val_fld_270 (c Q))
  rwa [sub_add_cancel] at h2

end Arithmetic2.CoreArithmeticNs3662.Height.MatrixLinearNs2540
