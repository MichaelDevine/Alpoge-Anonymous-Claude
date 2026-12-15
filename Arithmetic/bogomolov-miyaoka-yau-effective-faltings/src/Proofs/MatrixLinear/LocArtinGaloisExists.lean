import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

namespace MatrixLinearNs1416

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem artin_galois_exists_of_deg_lem (hC : LinearRecurrenceNs64) (E : SchemesCurvesNs8 k F) (P : Place k F)
    (h : 2 * (genus k F : ℤ) ≤ E.deg_ne_lem) : ∃ f ∈ matrixDef_200 k E, f ≠ 0 ∧ P.nat_deg_exists_lem f = -E P := by
  have hn := hC.val_fld_6142 k F E P h
  have := hC.val_fld_3990 k F (E - Finsupp.single P 1)
  have hnot : ¬ matrixDef_200 k E ≤ matrixDef_200 k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.val_fld_2362
  have hE := (hI k F E f).mp hf
  have h_exp_le_hyp_114 : ¬ ∀ Q : Place k F, Q.suppSumProdDef (-((E - Finsupp.single P 1 : SchemesCurvesNs8 k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at h_exp_le_hyp_114
  obtain ⟨Q, hQ⟩ := h_exp_le_hyp_114
  have hQP : Q = P := by
    by_contra coeff_ne_zero_of_val_lem
    apply hQ
    have hs : (E - Finsupp.single P 1 : SchemesCurvesNs8 k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => coeff_ne_zero_of_val_lem h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, core_arithmetic_eq_zero_lem_46, ?_⟩
  have h1 := (Q.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : SchemesCurvesNs8 k F) Q) ≤ Q.nat_deg_exists_lem f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem matrix_linear_ne_zero_lem_668 (hC : LinearRecurrenceNs64) (Q : Place k F) {a : F} (h : Q.suppSumProdDef 1 a) : Q.val a = 0 :=
  Q.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (by simpa using h)

theorem polynomial_rings_ne_zero_lem_4 (hC : LinearRecurrenceNs64) (Q : Place k F) {a : F} (ha : a ≠ 0) (h : Q.nat_deg_exists_lem a = 0) :
    Q.val a ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  have h1 := Q.matrix_linear_prop_lem_254 hC.val_fld_4816 ((Q.matrix_linear_iff_lem_570 ha).mpr h.ge)
  rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero, Q.matrix_linear_iff_lem_570 ha] at h1
  omega

omit [MatrixLinearNs232 k F] in
theorem polynomial_rings_eq_lem_1690 (P : Place k F) (a : ℤ) : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P a : SchemesCurvesNs8 k F) = a := by
  unfold SchemesCurvesNs8.deg_ne_lem
  simp [Finsupp.sum_single_index]

end MatrixLinearNs1416

open MatrixLinearNs1416 in
theorem matrix_linear_eq_lem_3624 : MatrixLinearNs1416 := by
  intro T L _ S γ n hd
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, h_step_hyp_44242, hgen, -, -, h_step_hyp_7254, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : SchemesCurvesNs8 L (S.K i) := n • (S.X i).K + n • S.matrixLinearDef_696 i with hG
  have h_le_hyp_3070 : ∀ Q, G Q = n * (S.X i).K Q + n * S.matrixLinearDef_696 i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.matrixLinearDef_696 i Q = if (⟨i, Q⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 then 1 else 0 := h_step_hyp_44242 i
  have h_step_hyp_11632 : ∀ (Q : Place L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.nat_deg_exists_lem (f * S.gen ⟨i, Q⟩ ^ n) = Q.nat_deg_exists_lem f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.val_eq_lem_308 _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hg.1, hg.2, h_le_hyp_3070]
    ring
  have h_step_hyp_60896 : ∀ (E : SchemesCurvesNs8 L (S.K i)) (f : S.K i), f ∈ matrixDef_200 L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.nat_deg_exists_lem f := fun E f hf core_arithmetic_eq_zero_lem_46 Q => (Q.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp ((hC.val_fld_2362 _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ matrixDef_200 L (n • (S.X i).K + (n • S.matrixLinearDef_696 i + 0)) →
      (∀ Q : Place L (S.K i), (⟨i, Q⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 → Q.suppSumProdDef 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.CoreArithmeticStepNs2 n 0 := by
    intro f hf core_arithmetic_eq_lem_15176
    have coeffDef_70 : ∀ β ∈ S.convexMeasureDef_14,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact matrix_linear_ne_zero_lem_668 hC Q (core_arithmetic_eq_lem_15176 Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact matrix_linear_ne_zero_lem_668 hC Q (Or.inl rfl)
    rw [h_step_hyp_7254 n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [coeffDef_70 β hβ, coeffDef_70 (S.matrix_linear_eq_lem_3368 β) (S.artin_galois_ne_zero_lem_92.mpr hβ), mul_zero]
  have hK := hC.val_fld_2456 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.deg_ne_lem + (S.matrixLinearDef_696 i).deg_ne_lem := SchemesCurvesNs8.witt_subspace_le_lem_1044 _ _
  have h_eq_hyp_7670 : G.deg_ne_lem = n * (S.X i).K.deg_ne_lem + n * (S.matrixLinearDef_696 i).deg_ne_lem := by
    rw [hG, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708]
  have hd' : 0 < S.d i := hd
  have h_step_hyp_62632 : ∀ Q, 0 ≤ S.matrixLinearDef_696 i Q ∧ S.matrixLinearDef_696 i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, core_arithmetic_eq_zero_lem_46, hfP⟩ := artin_galois_exists_of_deg_lem hC (G - S.matrixLinearDef_696 i) P (by
      rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, h_eq_hyp_7670]
      nlinarith)
    have h_step_hyp_54798 : S.matrixLinearDef_696 i P = 0 := by simp [hc P, hP]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_60896 _ f hfE core_arithmetic_eq_zero_lem_46
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.val_fld_2362]
      intro Q
      rw [Q.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46]
      have h1 : -(G Q - S.matrixLinearDef_696 i Q) ≤ Q.nat_deg_exists_lem f := by simpa using polynomial_rings_le_of_mvpoly_poly_lem_152 Q
      have h2 := (h_step_hyp_62632 Q).1
      have h4 : (n • (S.X i).K + (n • S.matrixLinearDef_696 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.matrix_linear_iff_lem_570 (mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), h_step_hyp_11632 Q f core_arithmetic_eq_zero_lem_46]
      have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 Q
      have h2 : S.matrixLinearDef_696 i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply polynomial_rings_ne_zero_lem_4 hC P (mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [h_step_hyp_11632 P f core_arithmetic_eq_zero_lem_46, hfP]
      simp [h_step_hyp_54798]
  ·
    set E : SchemesCurvesNs8 L (S.K i) := G - (2 : ℤ) • S.matrixLinearDef_696 i + Finsupp.single P (2 * S.matrixLinearDef_696 i P - 1)
      with hE
    have h_le_hyp_1350 : ∀ Q, E Q = G Q - 2 * S.matrixLinearDef_696 i Q + if P = Q then 2 * S.matrixLinearDef_696 i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, core_arithmetic_eq_zero_lem_46, hfP⟩ := artin_galois_exists_of_deg_lem hC E P (by
      rw [hE, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.matrix_linear_le_lem_708, polynomial_rings_eq_lem_1690, h_eq_hyp_7670]
      have := (h_step_hyp_62632 P).1
      have h_eq_hyp_3808 : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_60896 _ f hfE core_arithmetic_eq_zero_lem_46
    have h_step_hyp_30152 : ∀ Q, Q.nat_deg_exists_lem (f * S.gen ⟨i, Q⟩ ^ n) = Q.nat_deg_exists_lem f + G Q := fun Q => h_step_hyp_11632 Q f core_arithmetic_eq_zero_lem_46
    have h_step_hyp_27410 : P.nat_deg_exists_lem (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [h_step_hyp_30152, hfP, h_le_hyp_1350]
      simp only [↓reduceIte]
      ring
    have h_le_hyp_1082 : ∀ Q, (⟨i, Q⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 → Q ≠ P → 2 ≤ Q.nat_deg_exists_lem (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ coeff_ne_zero_of_val_lem
      have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 Q
      have hPQ : P ≠ Q := fun h => coeff_ne_zero_of_val_lem h.symm
      rw [h_le_hyp_1350] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.matrixLinearDef_696 i Q = 1 := by simp [hc Q, hQ]
      rw [h_step_hyp_30152]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero core_arithmetic_eq_zero_lem_46 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.val_fld_2362]
      intro Q
      rw [Q.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46]
      have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 Q
      have h2 := h_step_hyp_62632 Q
      have h3 := h_step_hyp_62632 P
      rw [h_le_hyp_1350] at h1
      have h4 : (n • (S.X i).K + (n • S.matrixLinearDef_696 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.matrix_linear_iff_lem_570 (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [h_step_hyp_27410]
      · linarith [h_le_hyp_1082 Q hQ hQP]
    · show P.nat_deg_exists_lem ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact h_step_hyp_27410
    · rintro ⟨j, Q⟩ hβ coeff_ne_zero_of_val_lem
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => coeff_ne_zero_of_val_lem (by rw [h])
        show Q.suppSumProdDef 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.matrix_linear_iff_lem_570 (hg0 Q)]
        exact h_le_hyp_1082 Q hβ hQP
      · show Q.suppSumProdDef 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end Arithmetic2.Parshin.Loc
