import Proofs.CombinatoricsGraph.CombinatoricsGraphNs342CombinatoricsGraphMem

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

open CombinatoricsGraphNs1004 in
theorem core_arithmetic_eq_lem_1358 : IsMatrixLinearEqPred1930 := by
  intro _ _ h_eq_hyp_7458 h_mem_hyp_3828 hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, mvpoly_poly_submodule_exists_lem_6⟩ := h_mem_hyp_3828 L Ω F S T hT
  obtain ⟨sp, val_fld_1804⟩ := mvpoly_poly_submodule_exists_lem_6 M
  obtain ⟨p, hp⟩ := h_eq_hyp_7458 L Ω F t hB X b S M hM T hT
  obtain ⟨h_step_hyp_49996, h_step_hyp_52076⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (val_fld_1804 p)
  have h_eq_hyp_2232 := hM.toCoreArithmeticNs1792
  have h_step_hyp_45636 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T → (M.derivDef_8 D sp p).par β = p (S.coreArithmeticDef_1080 T β) :=
    fun β h => if_pos h
  have h_step_hyp_33404 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∉ T → (M.derivDef_8 D sp p).par β = M.par (S.coreArithmeticDef_1080 T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.CoreArithmeticNs3758, η ∈ S.convexMeasureDef_14 → (S.matrix_linear_eq_lem_3368 η).1 ∈ T → S.log_eventually_lem_8 η ≠ η → ∃ c : Ω, M.v (S.log_eventually_lem_8 η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ matrixLinearDef_900 (b.1 c) = M.log_card_sum_le_lem η ∧ p η * p (S.log_eventually_lem_8 η) = algebraMap Ω F c := by
    intro η hη hj coeff_ne_zero_of_val_lem
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 coeff_ne_zero_of_val_lem
    have matrix_eq_lem_224 : S.log_eventually_lem_8 η ∈ S.convexMeasureDef_14 := (combinatorics_graph_ne_lem_24 S η).resolve_left coeff_ne_zero_of_val_lem
    have h_step_hyp_20038 : (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 η)).1 ∈ T := by rw [combinatorics_graph_mem_lem_86]; exact hj
    have h1 : M.v (S.log_eventually_lem_8 η).1 (p (S.log_eventually_lem_8 η)) = 1 := ((hp _ matrix_eq_lem_224 h_step_hyp_20038).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.log_eventually_lem_8 η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, h_eq_hyp_2232.ext] at this
    exact this
  have h_mem_hyp_1006 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T →
      (β ∈ D.coreArithmeticDef_86.convexMeasureDef_14 ↔ S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) ≠ S.coreArithmeticDef_1080 T β) := by
    intro β hj
    have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_58 hj)
    rw [D.coreArithmeticDef_86.inj_iff_lem_34]
    constructor
    · intro h e; apply h; apply inj_eq_lem_572; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.coreArithmeticDef_1080 T) e
  have h_step_hyp_28104 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∉ T → (β ∈ D.coreArithmeticDef_86.convexMeasureDef_14 ↔ S.coreArithmeticDef_1080 T β ∈ S.convexMeasureDef_14) := by
    intro β hj
    have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_588 hj)
    rw [D.coreArithmeticDef_86.inj_iff_lem_34, S.inj_iff_lem_34]
    constructor
    · intro h e; apply h; apply inj_eq_lem_572; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.coreArithmeticDef_1080 T) e
  let e : (M.derivDef_8 D sp p).CoreArithmeticNs40 M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.coreArithmeticDef_1080 T, inj_eq_lem_572⟩
      fst := fun _ => rfl
      combinatorics_graph_eq_lem_462 := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      genus := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have h_step_hyp_18496 : CoreArithmeticNs1792 b.1 (M.derivDef_8 D sp p).toCoreArithmeticNs3360 :=
    { ext := fun i c => h_eq_hyp_2232.ext i.1 c
      inj := fun i j h => Subtype.ext (h_eq_hyp_2232.inj (h : M.v i.1 = M.v j.1))
      zmod_le_lem_42 := fun i => h_eq_hyp_2232.zmod_le_lem_42 i.1
      zmod_le_lem_74 := fun i => h_eq_hyp_2232.zmod_le_lem_74 i.1
      val_iff_lem_208 := fun i => h_eq_hyp_2232.val_iff_lem_208 i.1
      core_arithmetic_eq_zero_lem_196 := fun i => h_eq_hyp_2232.core_arithmetic_eq_zero_lem_196 i.1
      prop_fld_1048 := fun i => h_eq_hyp_2232.prop_fld_1048 i.1
      frame := fun i => h_eq_hyp_2232.frame i.1 }
  have coreArithmeticDef_1500 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (M.derivDef_8 D sp p).par β ∈ (M.derivDef_8 D sp p).CoreArithmeticNs16 β ∧
      β.2.nat_deg_exists_lem ((M.derivDef_8 D sp p).red β.1 ((M.derivDef_8 D sp p).par β)) = 1 ∧
      (β ∈ D.coreArithmeticDef_86.convexMeasureDef_14 → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.derivDef_8 D sp p).par β * (M.derivDef_8 D sp p).par (D.coreArithmeticDef_86.matrix_linear_eq_lem_3368 β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_58 hj)
      have hη := combinatorics_graph_mem_lem_158 (η := S.coreArithmeticDef_1080 T β) β.1.2 hj
      obtain ⟨⟨hs1, det_eq_lem_132, h_le_hyp_13608⟩, -⟩ := hp _ hη hj
      have h_log_le_hyp_782 : M.v (S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β)).1 (p (S.coreArithmeticDef_1080 T β)) ≤ 1 := by
        by_cases coeff_ne_zero_of_val_lem : S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) = S.coreArithmeticDef_1080 T β
        · rw [coeff_ne_zero_of_val_lem, det_eq_lem_132]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj coeff_ne_zero_of_val_lem
          rw [hc]; exact hc1.le
      rw [h_step_hyp_45636 β hj]
      refine ⟨⟨fun x hx => hs1 x (((val_fld_1804 p β x).trans (iff_of_eq (if_pos hj))).mp hx), det_eq_lem_132.le, ?_⟩, h_le_hyp_13608, ?_⟩
      · change M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β)).1 (p (S.coreArithmeticDef_1080 T β)) ≤ 1
        rw [hf]; exact h_log_le_hyp_782
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((h_mem_hyp_1006 β hj).mp hb)
        have hj2 : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β))).1 ∈ T := by rw [hf, combinatorics_graph_mem_lem_86]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.coreArithmeticDef_1080 T β) * (M.derivDef_8 D sp p).par (D.matrix_linear_eq_lem_3368 β) = _
        rw [h_step_hyp_45636 _ hj2, hf]
        exact hpc
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_588 hj)
      obtain ⟨⟨hs1, det_eq_lem_132, h_le_hyp_13608⟩, h_le_hyp_1842, h_le_hyp_10968⟩ := hM.par (S.coreArithmeticDef_1080 T β)
      rw [h_step_hyp_33404 β hj]
      refine ⟨⟨fun x hx => hs1 x (((val_fld_1804 p β x).trans (iff_of_eq (if_neg hj))).mp hx), det_eq_lem_132, ?_⟩, h_le_hyp_1842, ?_⟩
      · change M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β)).1 (M.par (S.coreArithmeticDef_1080 T β)) ≤ 1
        rw [hf]; exact h_le_hyp_13608
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := h_le_hyp_10968 ((h_step_hyp_28104 β hj).mp hb)
        have hj2 : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β))).1 ∉ T := by rw [hf, S.prop_fld_1118]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.coreArithmeticDef_1080 T β) * (M.derivDef_8 D sp p).par (D.matrix_linear_eq_lem_3368 β) = _
        rw [h_step_hyp_33404 _ hj2, hf]
        exact hpc
  refine ⟨D.coreArithmeticDef_86, M.derivDef_8 D sp p, e, ⟨h_step_hyp_18496, h_step_hyp_49996, coreArithmeticDef_1500, h_step_hyp_52076⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change matrixLinearDef_900 (M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β)).1 ((M.derivDef_8 D sp p).par β)) =
      if (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T then M.log_card_sum_le_lem (S.coreArithmeticDef_1080 T β) else M.mvpolyPolySuppDef (S.coreArithmeticDef_1080 T β)
    by_cases hj : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_58 hj)
      have hη := combinatorics_graph_mem_lem_158 (η := S.coreArithmeticDef_1080 T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((h_mem_hyp_1006 β hj).mp hb)
      rw [if_pos hj, hf, h_step_hyp_45636 β hj, hc, hlg]
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β) := (D.spec β).trans (combinatorics_graph_eq_lem_588 hj)
      rw [if_neg hj, hf, h_step_hyp_33404 β hj]
      rfl

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
