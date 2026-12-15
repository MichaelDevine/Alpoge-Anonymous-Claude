import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical

theorem matrix_linear_eq_lem_6358 : IsMatrixLinearEqPred1108 := by
  intro core_arithmetic_eq_lem_17194 schemesCurvesDef_666 matrix_linear_iff_lem_120 norm_le_lem_972 absDef_184 tensorLiouvilleDef_126 IsCoreArithmeticEqPred2272 IsMvpolyPolyCoeffNeZeroPred L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := absDef_184 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := norm_le_lem_972 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := schemesCurvesDef_666 L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.combinatoricsGraphDef_72, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → MatrixLinearDefsNs X n x (cen M x) e ∧ (∀ j i, M.val_le_lem_110 X n i (e j) ≤ 1) ∧
      IsCoreArithmeticMemPred38 S n (M.sp x) (coreArithmeticDef_2488 M) fun j => M.norm_le_lem_972 X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := tensorLiouvilleDef_126 L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (core_arithmetic_eq_lem_17194 Ω F X n).2 d a D _ N e r q ha.lift ha.combinatoricsGraphDef_72 (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := IsMvpolyPolyCoeffNeZeroPred L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (IsCoreArithmeticEqPred2272 L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.convexMeasureDef_14, ρ β = 2 * ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β := by
    have : ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) (S.matrix_linear_eq_lem_3368 β) = ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β := by
      have mem : ∀ β ∈ S.convexMeasureDef_14, S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := fun β hβ => by
        simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.prop_fld_1118] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.matrix_linear_eq_lem_3368 S.matrix_linear_eq_lem_3368 mem mem (fun β _ => S.prop_fld_1118 β) (fun β _ => S.prop_fld_1118 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
