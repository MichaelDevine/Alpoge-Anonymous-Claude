import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10656 : IsArtinGaloisEqPred1966 := by
  intro G K hI h_step_hyp_24530 h_step_hyp_58844 hD L Ω F _ _ _ _ _ _ t hB X b S M hM hS β hβ η hη
  have n1 := (Finset.mem_filter.mp hβ).1
  have d1 := (Finset.mem_filter.mp hβ).2
  have sk := K.skel L S
  obtain ⟨v2, e2⟩ := (sk.2.2.2.2.1 hS β n1).2 hβ
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := sk.2.2.2.1 β n1 v2
  have matrix_linear_le_lem_2040 := (sk.2.2.2.2.1 hS β n1).1.mp hβ
  have d0 : S.d (S.matrix_linear_eq_lem_3368 β).1 = 0 := (hS.2 _ (S.artin_galois_ne_zero_lem_92.mpr n1)).mpr (by rwa [S.prop_fld_1118])
  have tt := (linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)
  obtain ⟨-, -, x1, core_arithmetic_le_lem_5742⟩ := K.coord L Ω F t hB X b S M hM (S.log_eventually_lem_8 β)
  have x0 : M.v (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)).1 (M.par (S.log_eventually_lem_8 β)) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have abelianHeightsDef_526 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : matrixLinearDef_900 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  obtain ⟨c, c0, c1, c2⟩ := ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem hB b
    (max_lt ((log_iff_lem_10 x0).mp (core_arithmetic_le_lem_5742 f1).1) ((log_iff_lem_10 abelianHeightsDef_526).mp (r1 ▸ hη)))
  have IsCoreArithmeticLtPred24 : b.1 c ≠ 0 := (map_ne_zero _).mpr c0
  have mid : M.CoreArithmeticNs2922 b.1 (S.log_eventually_lem_8 β) c := ⟨c2, fun _ => (le_max_left _ _).trans_lt c1⟩
  have hE : S.IsAbsMemPred20 {S.log_eventually_lem_8 β} := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact ⟨f1, fun h => S.inj_iff_lem_34.mp f1 (Finset.mem_singleton.mp h)⟩
  have polynomial_rings_mem_lem_312 := Finset.mem_singleton_self (S.log_eventually_lem_8 β)
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := h_step_hyp_24530 L Ω F t hB X b S M hM {S.log_eventually_lem_8 β} (fun _ => c) hE fun γ hγ =>
    Finset.mem_singleton.mp hγ ▸ mid
  have linear_recurrence_eq_lem_486 : S₁.matrix_linear_eq_lem_3368 (e.up β) = e.up (S.matrix_linear_eq_lem_3368 β) := R.keep β (fun h => f2 (Finset.mem_singleton.mp h).symm)
    fun h => matrix_linear_le_lem_2040 (Finset.mem_singleton.mp h ▸ e2)
  have linear_recurrence_eq_lem_500 := (R.cut _ polynomial_rings_mem_lem_312).2
  have m1 := (R.nodes β).mpr n1
  have log_sum_prod_exists_lem := (R.nodes _).mpr (S.artin_galois_ne_zero_lem_92.mpr f1)
  have complexAnalyticDef_38 : S₁.val (S₁.matrix_linear_eq_lem_3368 (e.up β)).1 = 2 := by rw [linear_recurrence_eq_lem_486, e.fst, R.val, v2]
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := (K.skel L S₁).2.2.2.1 _ m1 complexAnalyticDef_38
  have linear_recurrence_eq_lem_320 : S₁.log_eventually_lem_8 (e.up β) = S₁.matrix_linear_eq_lem_3368 (e.up (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β))) := by
    rcases (artin_galois_eq_lem_10278 _ log_sum_prod_exists_lem).mp (by rw [linear_recurrence_eq_lem_486, e.fst, e.fst, tt]) with h | h
    · exact (f2 (S.inj_bij_eq_lem_2 (e.up.injective (h.trans linear_recurrence_eq_lem_486)))).elim
    · rw [h, S₁.prop_fld_1118]
  have linear_recurrence_eq_lem_844 : (S₁.log_eventually_lem_8 (e.up β)).1 ≠ (e.up β).1 := by
    rw [linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_500, e.fst]
    exact ((R.core_arithmetic_eq_lem_5888 _ polynomial_rings_mem_lem_312).1 _).symm
  have hL : S₁.CoreArithmeticStruct336 {(S₁.matrix_linear_eq_lem_3368 (e.up β)).1} := by
    refine ⟨?_, fun γ hγ h1 h2 => S₁.other γ (S₁.inj_iff_lem_34.mp hγ) (h2.trans h1.symm), fun γ hγ h _ => ?_⟩
    · rintro _ rfl
      refine ⟨?_, .inr complexAnalyticDef_38⟩
      rw [linear_recurrence_eq_lem_486, e.fst, e.genus]
      exact (hS.1 _).2 d0
    · rcases (artin_galois_eq_lem_10278 _ (S₁.artin_galois_ne_zero_lem_92.mpr hγ)).mp h with h | h <;> rw [S₁.inj_bij_eq_lem_2 h]
      · exact linear_recurrence_eq_lem_844
      · rw [coreArithmeticDef_2204]
        exact linear_recurrence_eq_lem_844.symm
  obtain ⟨S₂, M₂, e', h₂, p1, -, p2, core_arithmetic_ne_zero_lem_70⟩ := hD L Ω F t hB X b S₁ M₁ h₁ _ hL
  obtain ⟨i', hi'⟩ := (p1 (e.up β).1).mp (S₁.other _ (S₁.inj_iff_lem_34.mp m1)).symm
  obtain ⟨β', hβ'⟩ := e'.combinatorics_graph_eq_lem_462 _ _ hi'.symm
  have abelian_heights_eq_lem_2914 : β' ∈ S₂.convexMeasureDef_14 := S₂.inj_iff_lem_34.mpr fun h => by
    have := p2 β'
    rw [h, hβ', MatrixLinearNs2202.next, if_pos (Set.mem_singleton _)] at this
    exact g2 this.symm
  have len : M₂.mvpolyPolySuppDef β' = M.log_card_sum_le_lem β - matrixLinearDef_900 (b.1 c) := by
    rw [core_arithmetic_ne_zero_lem_70 β' abelian_heights_eq_lem_2914, hβ', if_pos (Set.mem_singleton _), ComplexAnalyticNs64.log_card_sum_le_lem, linear_recurrence_eq_lem_320,
      ((K.coord L Ω F t hB X b S₁ M₁ h₁ _).2.2.2 log_sum_prod_exists_lem).2, ComplexAnalyticNs64.mvpolyPolySuppDef, ComplexAnalyticNs64.mvpolyPolySuppDef, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e.fst, e.v, R.par, R.par,
      (hI L Ω F t hB X b S M hM _ c _ c0 mid (hm _ polynomial_rings_mem_lem_312)).2.2.2 f1, ComplexAnalyticNs64.log_card_sum_le_lem, add_sub_assoc]
    rfl
  refine ⟨S₂, M₂, h₂, β', abelian_heights_eq_lem_2914, ?_, fun a => ?_, ?_, ?_⟩
  · rw [← e'.v, ← e'.fst, hβ', e.fst, e.v]
  · rw [← e'.ord, hβ', e.ord]
  · have := (log_iff_lem_6 IsCoreArithmeticLtPred24 abelianHeightsDef_526).mpr ((le_max_right _ _).trans c1.le)
    linarith
  · have := (log_iff_lem_10 IsCoreArithmeticLtPred24).mpr c2
    linarith

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
