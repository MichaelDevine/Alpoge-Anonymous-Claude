import Proofs.CombinatoricsGraph.CombinatoricsGraphNs342CombinatoricsGraphMem

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open scoped Classical

open CombinatoricsGraphNs1004 in
theorem core_arithmetic_eq_lem_8288 : IsArtinGaloisEqPred2080 := by
  intro _ _ val_fld_6544 hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ val_fld_1804
  have h_step_hyp_30152 : ∀ (f : F) (γ γ' : S.CoreArithmeticNs3758), γ = γ' → γ.2.nat_deg_exists_lem (M.red γ.1 f) = γ'.2.nat_deg_exists_lem (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have h_step_hyp_22702 : ∀ β : D.coreArithmeticDef_86.CoreArithmeticNs3758, (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T → S.val (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.next T (S.coreArithmeticDef_1080 T β) := D.spec β
    have h2' : M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 ∈ T
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) := hs.trans (combinatorics_graph_eq_lem_58 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.derivDef_8 D sp p).Over x β), x.nat_deg_exists_lem a) =
          ∑ᶠ (x) (_ : M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β)).1 x), x.nat_deg_exists_lem a :=
        finsum_congr fun x => by rw [propext ((val_fld_1804 β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.coreArithmeticDef_86.convexMeasureDef_14 ↔ S.log_eventually_lem_8 (S.coreArithmeticDef_1080 T β) ≠ S.coreArithmeticDef_1080 T β := by
        rw [D.coreArithmeticDef_86.inj_iff_lem_34]
        constructor
        · intro h e; apply h; apply inj_eq_lem_572; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.coreArithmeticDef_1080 T) e
      rw [hsum, val_fld_6544 L Ω F t hB X b S M hM _ (combinatorics_graph_mem_lem_158 (η := S.coreArithmeticDef_1080 T β) β.1.2 hj) (h_step_hyp_22702 β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.coreArithmeticDef_86.convexMeasureDef_14
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_step_hyp_30152 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T β) := hs.trans (combinatorics_graph_eq_lem_588 hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.derivDef_8 D sp p).Over x β), x.nat_deg_exists_lem a) =
          ∑ᶠ (x) (_ : M.Over x (S.coreArithmeticDef_1080 T β)), x.nat_deg_exists_lem a :=
        finsum_congr fun x => by rw [propext ((val_fld_1804 β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.coreArithmeticDef_86.convexMeasureDef_14 ↔ S.coreArithmeticDef_1080 T β ∈ S.convexMeasureDef_14 := by
        rw [D.coreArithmeticDef_86.inj_iff_lem_34, S.inj_iff_lem_34]
        constructor
        · intro h e; apply h; apply inj_eq_lem_572; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.coreArithmeticDef_1080 T) e
      rw [hsum, hM.slope (S.coreArithmeticDef_1080 T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.coreArithmeticDef_86.convexMeasureDef_14
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (h_step_hyp_30152 _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have polynomial_rings_prop_of_mvpoly_poly_lem_238 : ∀ h_det_ne_zero_hyp_26 : S.CoreArithmeticNs3758, h_det_ne_zero_hyp_26.1 ∈ T → M.CoreArithmeticNs16 h_det_ne_zero_hyp_26 = M.CoreArithmeticNs16 γ → ∃ β, ∀ a ∈ (M.derivDef_8 D sp p).CoreArithmeticNs16 β, w a ≤ 1 := by
      intro h_det_ne_zero_hyp_26 h0 hO
      obtain ⟨δ, hδ, prop_fld_1244⟩ := matrix_linear_eq_of_zmod_lem_102 hT h0
      have h_mem_hyp_3950 : δ.1 ∈ T := by rw [prop_fld_1244]; exact h0
      refine ⟨injDef_56 (γ := S.matrix_linear_eq_lem_3368 δ) (hT.IsMatrixLePred24 δ hδ h_mem_hyp_3950), fun a ha => ?_⟩
      obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864⟩ := ha
      have hj : (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 δ)).1 ∈ T := by rw [S.prop_fld_1118]; exact h_mem_hyp_3950
      have hj' : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T (injDef_56 (γ := S.matrix_linear_eq_lem_3368 δ) (hT.IsMatrixLePred24 δ hδ h_mem_hyp_3950)))).1 ∈ T := hj
      have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 (injDef_56 (γ := S.matrix_linear_eq_lem_3368 δ) (hT.IsMatrixLePred24 δ hδ h_mem_hyp_3950))) = S.log_eventually_lem_8 (S.matrix_linear_eq_lem_3368 δ) :=
        (D.spec _).trans (combinatorics_graph_eq_lem_58 hj')
      have h_log_le_hyp_782 : M.v (S.log_eventually_lem_8 (S.matrix_linear_eq_lem_3368 δ)).1 a ≤ 1 := by
        have := polynomial_rings_eq_lem_5864
        change M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 (injDef_56 (γ := S.matrix_linear_eq_lem_3368 δ) (hT.IsMatrixLePred24 δ hδ h_mem_hyp_3950)))).1 a ≤ 1 at this
        rwa [hf] at this
      have h_eq_hyp_2502 : ∀ x, M.CoreArithmeticNs212 (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 δ)).1 x → x.suppSumProdDef 0 a := fun x hx =>
        polynomial_rings_lt_lem_106 x (((val_fld_1804 _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.matrix_linear_eq_lem_3368 δ) (S.artin_galois_ne_zero_lem_92.mpr hδ) (h_step_hyp_22702 _ hj') a h_eq_hyp_2502 matrix_linear_eq_lem_2406 h_log_le_hyp_782 h_det_ne_zero_hyp_26
        (by rw [S.prop_fld_1118, prop_fld_1244])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_238 γ h1 rfl
    by_cases h2 : (S.matrix_linear_eq_lem_3368 γ).1 ∈ T
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_238 (S.matrix_linear_eq_lem_3368 γ) h2 (M.artin_galois_iff_lem_772 γ)
    refine ⟨injDef_56 (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864⟩ := ha
    have h2' : (S.matrix_linear_eq_lem_3368 (S.coreArithmeticDef_1080 T (injDef_56 (γ := γ) h1))).1 ∉ T := h2
    have hf : S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 (injDef_56 (γ := γ) h1)) = S.matrix_linear_eq_lem_3368 γ := (D.spec _).trans (combinatorics_graph_eq_lem_588 h2')
    have h_log_le_hyp_782 : M.v (S.matrix_linear_eq_lem_3368 γ).1 a ≤ 1 := by
      have := polynomial_rings_eq_lem_5864
      change M.v (S.coreArithmeticDef_1080 T (D.matrix_linear_eq_lem_3368 (injDef_56 (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => polynomial_rings_lt_lem_106 x (((val_fld_1804 _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), matrix_linear_eq_lem_2406, h_log_le_hyp_782⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
