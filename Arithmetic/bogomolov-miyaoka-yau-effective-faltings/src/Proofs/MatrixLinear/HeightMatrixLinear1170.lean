import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.MatrixLinear.MatrixLinearNs2540PolynomialRingsEq

namespace Arithmetic2.CoreArithmeticNs3662.Height

open scoped Classical

namespace MatrixLinearNs2540

variable {L : Type} [Field L] (S : MatrixLinearNs2202 L)

noncomputable def matrixLinearDef_1170 (i : S.ι) : SchemesCurvesNs8 L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.matrixLinearDef_696 i

theorem matrix_linear_ne_zero_lem_730 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs3288) (i : S.ι) (P : Place L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.nat_deg_exists_lem (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = matrixLinearDef_1170 S i P := by
  obtain ⟨h0, h_step_hyp_30152⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 h0, h_step_hyp_30152]
  simp [matrixLinearDef_1170]
  ring

theorem supp_lt_lem_8 (hM : CoreArithmeticNs3288) (i : S.ι) : ∀ P ∈ (S.matrixLinearDef_696 i).support, S.matrixLinearDef_696 i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem supp_mem_lem_32 (hM : CoreArithmeticNs3288) {δ : S.CoreArithmeticNs3758} (hδ : δ ∈ S.convexMeasureDef_14) : δ.2 ∈ (S.matrixLinearDef_696 δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem matrix_linear_mem_lem_1452 (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ matrixDef_200 L (matrixLinearDef_1170 S i))
    (hnd : ∀ δ ∈ S.convexMeasureDef_14, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.matrix_linear_eq_lem_3368 δ).2.val (y (S.matrix_linear_eq_lem_3368 δ).1 * S.gen (S.matrix_linear_eq_lem_3368 δ) ^ (3 : ℤ))) : y ∈ S.CoreArithmeticStepNs2 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, matrixLinearDef_1170] using hy i, hnd⟩

theorem supp_exists_lem_34 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs3288) (i : S.ι) (hi : 0 < S.d i) (B : SchemesCurvesNs8 L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (h_step_hyp_16512 : B.deg_ne_lem ≤ (S.matrixLinearDef_696 i).deg_ne_lem + 1) (c : Place L (S.K i) → L) :
    ∃ f ∈ matrixDef_200 L (matrixLinearDef_1170 S i), ∀ P ∈ B.support, P.suppSumProdDef 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  supp_exists_lem_44 hC (matrixLinearDef_1170 S i) B hB (by
    have hK := hC.val_fld_2456 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).deg_ne_lem + (S.matrixLinearDef_696 i).deg_ne_lem := SchemesCurvesNs8.witt_subspace_le_lem_1044 _ _
    rw [matrixLinearDef_1170, SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => matrix_linear_ne_zero_lem_730 S hC hM i P) c

theorem core_arithmetic_le_lem_5394 (hC : LinearRecurrenceNs64) (hM : CoreArithmeticNs3288) (hS : S.IsMatrixLinearIffPred42) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.CoreArithmeticStepNs2 3 0, (∀ i (P : Place L (S.K i)), P.suppSumProdDef 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.convexMeasureDef_14, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.matrix_linear_eq_lem_3368 δ).2.val (y (S.matrix_linear_eq_lem_3368 δ).1 * S.gen (S.matrix_linear_eq_lem_3368 δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : Place L (S.K j), P.nat_deg_exists_lem (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, coreArithmeticDef_2740⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := artin_galois_exists_of_deg_lem hC (matrixLinearDef_1170 S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).deg_ne_lem + (S.matrixLinearDef_696 j).deg_ne_lem := SchemesCurvesNs8.witt_subspace_le_lem_1044 _ _
    rw [matrixLinearDef_1170, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_le_lem_708]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have core_arithmetic_eq_lem_15176 : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ matrixDef_200 L (matrixLinearDef_1170 S i) ∧ ∀ P ∈ (S.matrixLinearDef_696 i).support,
      P.suppSumProdDef 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.matrix_linear_eq_lem_3368 ⟨i, P⟩).2.val (z (S.matrix_linear_eq_lem_3368 ⟨i, P⟩).1 * S.gen (S.matrix_linear_eq_lem_3368 ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := supp_exists_lem_34 S hC hM i hi (S.matrixLinearDef_696 i) (supp_lt_lem_8 S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using core_arithmetic_eq_lem_15176
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have h_mem_hyp_2778 : ∀ i, y i ∈ matrixDef_200 L (matrixLinearDef_1170 S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have h_step_hyp_59288 : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.convexMeasureDef_14, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.matrix_linear_eq_lem_3368 δ).2.val (y (S.matrix_linear_eq_lem_3368 δ).1 * S.gen (S.matrix_linear_eq_lem_3368 δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have h_eq_hyp_3362 : ¬ 0 < S.d (S.matrix_linear_eq_lem_3368 δ).1 := fun h => by have := (coreArithmeticDef_2740 δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (supp_mem_lem_32 S hM hδ)).2
      simp only [y, hi, h_eq_hyp_3362, ↓reduceIte]
      rw [this]
      norm_num
    · have h_norm_lt_hyp_44 : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have h_eq_hyp_3362 : 0 < S.d (S.matrix_linear_eq_lem_3368 δ).1 := (coreArithmeticDef_2740 δ hδ).mp h_norm_lt_hyp_44
      have := ((hf _ h_eq_hyp_3362).2 _ (supp_mem_lem_32 S hM (S.artin_galois_ne_zero_lem_92.mpr hδ))).2
      simp only [y, hi, h_eq_hyp_3362, ↓reduceIte]
      rw [this, S.prop_fld_1118]
      norm_num
  refine ⟨y, matrix_linear_mem_lem_1452 S y h_mem_hyp_2778 hnd, fun i P => artin_galois_eq_lem_1070 hC (h_mem_hyp_2778 i) (matrix_linear_ne_zero_lem_730 S hC hM i P).2, hnd,
    h_step_hyp_59288 ▸ hs0, fun P => ?_⟩
  rw [h_step_hyp_59288, hC.val_eq_lem_308 L (S.K j) P _ _ hs0 (matrix_linear_ne_zero_lem_730 S hC hM j P).1, hsP, (matrix_linear_ne_zero_lem_730 S hC hM j P).2]
  ring

end MatrixLinearNs2540

open MatrixLinearNs2540 in
theorem matrix_linear_eq_lem_12592 : IsMatrixLinearEqPred34 := by
  intro hC hM L _ S hS β
  obtain ⟨hd, coreArithmeticDef_2740⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases polynomial_rings_eq_lem_496 : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := core_arithmetic_le_lem_5394 S hC hM ⟨hd, coreArithmeticDef_2740⟩ β.1 polynomial_rings_eq_lem_496
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.convexMeasureDef_14
  · have hj : S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := by
      have h2 := coreArithmeticDef_2740 β hn
      have := (hd (S.matrix_linear_eq_lem_3368 β).1).1
      by_contra h
      exact polynomial_rings_eq_lem_496 (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := core_arithmetic_le_lem_5394 S hC hM ⟨hd, coreArithmeticDef_2740⟩ _ hj
    have coeff_ne_zero_of_val_lem : (S.matrix_linear_eq_lem_3368 β).2.val (y (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.matrix_linear_eq_lem_3368 β).2
      have h0 : y (S.matrix_linear_eq_lem_3368 β).1 * S.gen (S.matrix_linear_eq_lem_3368 β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (matrix_linear_ne_zero_lem_730 S hC hM _ (S.matrix_linear_eq_lem_3368 β).2).1
      exact ((S.matrix_linear_eq_lem_3368 β).2.core_arithmetic_iff_lem_16 hC h0 (Or.inr hp.ge)).mpr hp
    have zmodDef_48 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using coeff_ne_zero_of_val_lem
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => zmodDef_48 (by rw [h]; exact artin_galois_eq_zero_lem_6 hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.core_arithmetic_iff_lem_16 hC h0 (hreg β.1 β.2)).mp zmodDef_48⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm polynomial_rings_eq_lem_496)
  have h_ne_zero_hyp_1696 : S.matrixLinearDef_696 β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : SchemesCurvesNs8 L (S.K β.1) := S.matrixLinearDef_696 β.1 + Finsupp.single β.2 1 with h_step_hyp_21066
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases h_step_hyp_31076 : P = β.2
    · subst h_step_hyp_31076
      simp [h_step_hyp_21066, h_ne_zero_hyp_1696]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [h_step_hyp_21066, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm h_step_hyp_31076, ↓reduceIte,
        add_zero] at hP ⊢
      exact supp_lt_lem_8 S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := supp_exists_lem_34 S hC hM β.1 hi _ hB
    (by rw [h_step_hyp_21066, SchemesCurvesNs8.witt_subspace_le_lem_1044, polynomial_rings_eq_lem_1690]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.matrixLinearDef_696 β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases h_step_hyp_31076 : P = β.2
    · subst h_step_hyp_31076; simp [h_step_hyp_21066, h_ne_zero_hyp_1696]
    · rw [Finsupp.mem_support_iff]
      simpa [h_step_hyp_21066, Finsupp.single_apply, Ne.symm h_step_hyp_31076] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have witt_subspace_eq_zero_lem_174 : ∀ δ ∈ S.convexMeasureDef_14, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [supp_lt_lem_8 S hM _ P (supp_mem_lem_32 S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact artin_galois_eq_zero_lem_6 hC _
  have h_mem_hyp_2778 : ∀ i, y i ∈ matrixDef_200 L (matrixLinearDef_1170 S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := matrix_linear_mem_lem_1452 S y h_mem_hyp_2778 fun δ hδ => by
    rw [witt_subspace_eq_zero_lem_174 δ hδ, witt_subspace_eq_zero_lem_174 _ (S.artin_galois_ne_zero_lem_92.mpr hδ), mul_zero]
  have h_step_hyp_48522 : β.2 ∈ B.support := by simp [h_step_hyp_21066, h_ne_zero_hyp_1696]
  obtain ⟨hreg, zmodDef_48⟩ := hfv β.2 h_step_hyp_48522
  simp only [↓reduceIte] at zmodDef_48
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, artin_galois_eq_zero_lem_6 hC] at zmodDef_48; exact zero_ne_one zmodDef_48
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.core_arithmetic_iff_lem_16 hC h0 hreg).mp (by rw [zmodDef_48]; exact one_ne_zero)

end Arithmetic2.CoreArithmeticNs3662.Height
