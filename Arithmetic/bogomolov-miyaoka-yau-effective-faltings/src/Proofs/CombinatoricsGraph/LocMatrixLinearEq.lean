import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem matrix_linear_eq_lem_10772 : IsMatrixLinearEqPred1786 := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have matrixLinearDef_486 := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have polynomial_rings_eq_lem_3886 := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.val_fld_652
  have en : ∀ {β}, β ∈ S.coreArithmeticDef_324 ↔ β ∈ S.convexMeasureDef_14 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.coreArithmeticDef_324, S.val (S.matrix_linear_eq_lem_3368 β).1 = 2 ∧ S.log_eventually_lem_8 β ∈ S.coreArithmeticDef_324 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have h_step_hyp_22642 := fun γ => M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 γ hE.small.2.le
  have core_arithmetic_eq_lem_17194 := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.det_eq_lem_278.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.det_eq_lem_278.1 h)).2 ((hE.det_eq_lem_278.2 β (hE.det_eq_lem_278.1 h)).mp h)
  have core_arithmetic_eq_lem_17954 := fun β h => core_arithmetic_eq_lem_17194 β h s hP.mem.1 (hP.node β (en.1 (hE.det_eq_lem_278.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => core_arithmetic_eq_lem_17194 β h t hP.mem.2.1 (hP.node β (en.1 (hE.det_eq_lem_278.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.convexMeasureDef_14, ∀ a, CoreArithmeticNs3540 X M (S.matrix_linear_eq_lem_3368 γ) k s t a → CoreArithmeticNs3540 X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
    rw [M.artin_galois_iff_lem_772] at hu core_arithmetic_eq_lem_15176
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 core_arithmetic_eq_lem_15176, ?_⟩
    rw [(T.loc.val_fld_974 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, IsMatrixLinearExistsPred226 M β a → CoreArithmeticNs3540 X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.det_eq_lem_278.1 hβ)).1
    obtain ⟨a1, m1, g1, log_sum_prod_exists_lem, -, e1⟩ := (core_arithmetic_eq_lem_17954 β hβ).2
    obtain ⟨a0, abelian_heights_eq_lem_2914, matrixLinearDef_936, val_fld_1812, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, convexMeasureDef_642⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := id β
    rw [convex_measure_eq_lem_128, e1, core_arithmetic_le_lem_3670 n1 _ m1 _ (core_arithmetic_le_lem_4728 μ hE.small.2.le _ log_sum_prod_exists_lem)] at l1
    rw [convex_measure_eq_lem_128, e0, core_arithmetic_le_lem_3670 n1 _ abelian_heights_eq_lem_2914 _ (core_arithmetic_le_lem_4728 μ hE.small.2.le _ val_fld_1812)] at convexMeasureDef_642
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have abelianHeightsDef_526 : M.red β.1 a1 ≠ 0 := fun h => by simp [h, Place.artin_galois_eq_zero_lem_4] at l1
      rw [hC.val_eq_lem_308 _ _ _ _ _ x0 abelianHeightsDef_526, x1] at l1
      exact (Place.core_arithmetic_iff_lem_16 _ hC abelianHeightsDef_526 (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (Place.matrix_linear_iff_lem_4 _ hC (hm.value β _ abelian_heights_eq_lem_2914).1).mpr <| by
      by_cases abelianHeightsDef_526 : M.red β.1 a0 = 0
      · exact .inl abelianHeightsDef_526
      · rw [Place.matrix_linear_iff_lem_570 _ (mul_ne_zero x0 abelianHeightsDef_526), hC.val_eq_lem_308 _ _ _ _ _ x0 abelianHeightsDef_526, x1] at convexMeasureDef_642
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace abelian_heights_eq_lem_2914 : a0 ∈ M.ring hC β := abelian_heights_eq_lem_2914
    replace log_sum_prod_exists_lem : g1 ∈ M.ring hC β := log_sum_prod_exists_lem
    replace val_fld_1812 : matrixLinearDef_936 ∈ M.ring hC β := val_fld_1812
    have witt_subspace_eq_lem_336 := mul_mem m1 val_fld_1812
    have core_arithmetic_exists_lem_182 := mul_mem abelian_heights_eq_lem_2914 (neg_mem log_sum_prod_exists_lem)
    obtain ⟨d0, d1⟩ := ((polynomial_rings_eq_lem_3886 β).2.2.2 _ (add_mem witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182)).2.2.2.mp (by
      rw [(core_arithmetic_le_lem_2850 _ witt_subspace_eq_lem_336 _ core_arithmetic_exists_lem_182).1, (core_arithmetic_le_lem_2850 _ m1 _ val_fld_1812).2, (core_arithmetic_le_lem_2850 _ abelian_heights_eq_lem_2914 _ (neg_mem log_sum_prod_exists_lem)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem val_fld_1812 (mul_mem (h_step_hyp_22642 β) ha)) (mul_mem abelian_heights_eq_lem_2914 ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem log_sum_prod_exists_lem (mul_mem (h_step_hyp_22642 β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have matrix_linear_le_of_matrix_lem_2 : ∀ γ : S.CoreArithmeticNs3758, S.d γ.1 = 0 → S.matrix_linear_eq_lem_3368 γ ∉ E → ∀ a ∈ M.CoreArithmeticNs16 γ, CoreArithmeticNs3540 X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨h_step_hyp_59176, abelianHeightsDef_210⟩ := Finset.mem_filter.mp hδ
    have matrix_linear_le_lem_2040 : S.matrix_linear_eq_lem_3368 δ ∈ S.coreArithmeticDef_324 := en.2 ⟨S.artin_galois_ne_zero_lem_92.mpr h_step_hyp_59176, (hS.2 δ h_step_hyp_59176).mp (abelianHeightsDef_210 ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.matrix_linear_eq_lem_3368 β).1 := by
      by_cases h2 : S.matrix_linear_eq_lem_3368 δ ∈ E
      · exact ⟨_, h2, by rw [S.prop_fld_1118, abelianHeightsDef_210]⟩
      · obtain ⟨f1, -, -, linear_recurrence_eq_lem_836⟩ := fb _ matrix_linear_le_lem_2040
        exact ⟨_, not_not.mp (mt (hE.det_eq_lem_278.2 _ matrix_linear_le_lem_2040).mpr h2), by
          rw [(linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl), S.prop_fld_1118, abelianHeightsDef_210]⟩
    obtain ⟨u, hu, e'⟩ := (core_arithmetic_eq_lem_17954 β hβ).1 γ e fun h2 => h' (by rwa [h2, S.prop_fld_1118])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha matrix_eq_zero_lem_168
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (matrix_eq_zero_lem_168 (.inl h1))
  by_cases h2 : S.matrix_linear_eq_lem_3368 γ ∈ E
  · exact fl γ (S.artin_galois_ne_zero_lem_92.mp (en.1 (hE.det_eq_lem_278.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (matrix_eq_zero_lem_168 (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact matrix_linear_le_of_matrix_lem_2 γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.convexMeasureDef_14
  · exact fl γ h4 _ (matrix_linear_le_of_matrix_lem_2 _ ((hS.2 _ (S.artin_galois_ne_zero_lem_92.mpr h4)).mpr (by rwa [S.prop_fld_1118])) (by rwa [S.prop_fld_1118]) a
      (by rwa [M.artin_galois_iff_lem_772]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((polynomial_rings_eq_lem_3886 γ).2.2.2 _ ((matrixLinearDef_486 s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((polynomial_rings_eq_lem_3886 γ).2.2.2 _ ((matrixLinearDef_486 t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end Arithmetic2.Parshin.Loc
