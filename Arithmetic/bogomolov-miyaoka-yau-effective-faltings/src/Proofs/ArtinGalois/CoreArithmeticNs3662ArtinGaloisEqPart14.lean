import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ZmodEqLin

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

theorem artin_galois_eq_lem_188 : IsArtinGaloisEqPred2020 := by
  intro h_eq_hyp_1778 h_ne_zero_hyp_1494 h_le_hyp_1704 h_step_hyp_56208 hI h_eq_hyp_594 IsConvexMeasureExistsPred82 hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : SchemesCurvesNs8 k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have h_finrank_le_hyp_124 : E.deg_ne_lem = 0 := by rw [hE, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.polynomial_rings_eq_lem_1690, SchemesCurvesNs8.polynomial_rings_eq_lem_1690]; ring
  have hl := h_le_hyp_1704 k F E (by rw [h_finrank_le_hyp_124, hg]; norm_num)
  rw [h_finrank_le_hyp_124, hg] at hl
  have coeff_ne_zero_of_val_lem : matrixDef_200 k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  rw [hI k F] at hxE
  have IsSumExistsPred28 : ∀ R : Place k F, -(E R) ≤ R.nat_deg_exists_lem x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : Place k F, (core_arithmetic_eq_lem_300 k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (core_arithmetic_eq_lem_300 k x + E) R := by
      intro R; rw [Finsupp.add_apply, supp_eq_lem IsConvexMeasureExistsPred82 hx0]; have := IsSumExistsPred28 R; omega
    have hsum : (core_arithmetic_eq_lem_300 k x + E).deg_ne_lem = 0 := by rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, h_eq_hyp_594 k F x hx0, h_finrank_le_hyp_124]; ring
    intro R
    by_contra h_step_hyp_14068
    have hmem : R ∈ (core_arithmetic_eq_lem_300 k x + E).support := Finsupp.mem_support_iff.mpr h_step_hyp_14068
    unfold SchemesCurvesNs8.deg_ne_lem Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact h_step_hyp_14068 this
  have h_step_hyp_16668 : ∀ R : Place k F, R.nat_deg_exists_lem x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, supp_eq_lem IsConvexMeasureExistsPred82 hx0] at this; omega
  have h_step_hyp_12922 : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have h_le_hyp_1350 : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have h_le_hyp_1800 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.nat_deg_exists_lem x = 1 := by rw [h_step_hyp_16668, h_step_hyp_12922]; norm_num
  have hxQ : Q.nat_deg_exists_lem x = -1 := by rw [h_step_hyp_16668, h_le_hyp_1350]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [h_step_hyp_16668, h_le_hyp_1800 R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, h_step_hyp_59630⟩ := h_step_hyp_56208 k F x hnc
  have h_step_hyp_44780 : core_arithmetic_eq_lem_300 k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [supp_eq_lem IsConvexMeasureExistsPred82 hx0, h_step_hyp_16668, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 = 1 := by
    rw [h_step_hyp_44780]
    unfold SchemesCurvesNs8.artinGaloisDef_748
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at h_step_hyp_59630
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast h_step_hyp_59630.symm)

end Arithmetic2.CoreArithmeticNs3662
