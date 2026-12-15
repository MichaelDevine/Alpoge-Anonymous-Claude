module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem matrix_linear_eq_zero_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {v : WittSubspaceAbstractNs p} {l : ℕ} (c : WittSubspaceNs46 p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem matrix_linear_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {v : WittSubspaceAbstractNs p} {l : ℕ} {c : WittSubspaceNs46 p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (matrix_linear_eq_zero_of_prime_lem_10 c e)

theorem matrix_linear_prop_lem_1488 (log_eventually_lem_8 : MatrixLinearNs2168) (h_step_hyp_25310 : CoreArithmeticNs2334) (h_step_hyp_7784 : WittSubspaceNs1106) (fname : CoreArithmeticNs2404)
    (h_step_hyp_23784 : CoreArithmeticNs536) (h_step_hyp_46434 : IsPrimeLePred110) (IsCombinatoricsGraphIffPred16 : IsPrimeZmodExistsPred20) (h_step_hyp_34282 : MatrixLinearNs2758) (h_step_hyp_46126 : CoreArithmeticNs1596)
    (hz : MatrixLinearNs892) (h_step_hyp_4296 : CoreArithmeticNs668) (h_step_hyp_60614 : IsPrimeEqPred120) (h_step_hyp_50058 : CoreArithmeticNs3378) : IsWittSubspaceNeZeroPred24 := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_cont_hyp_126
  obtain ⟨i, h_le_hyp_14560, h_step_hyp_20834, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (convexMeasureDef_40 l)).support))
  have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := fun e => h_le_hyp_14560 (e ▸ Finset.mem_insert_self _ _)
  have h_eq_hyp_7176 : v i = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact h_le_hyp_14560 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (convexMeasureDef_40 l) i = 0 := fun l hl => by
    by_contra coeff_ne_zero_of_val_lem
    exact h_le_hyp_14560 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 coeff_ne_zero_of_val_lem⟩)))
  obtain ⟨s, hs⟩ := h_step_hyp_25310 p m i
  obtain ⟨h_deriv_hyp_28, hu', hi', supp_deg_mem_lem⟩ := h_step_hyp_7784 p m g v i h0 hg0 hgh hu
  obtain ⟨matrix_linear_eventually_lem_124, e1⟩ := log_eventually_lem_8 p m Ω κ X Λ s i v j hs h0 h_eq_hyp_7176 hu hj
  obtain ⟨h_step_hyp_23588, e2⟩ := log_eventually_lem_8 p m Ω κ X Λ s i (wittSubspaceDef_1040 g v) j hs h_deriv_hyp_28 (hi' hgi) hu' hj
  have abelian_heights_le_lem_94 := h_step_hyp_46126 lim IsCombinatoricsGraphIffPred16 h_step_hyp_34282 hz h_step_hyp_46434 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toWittSubspaceStruct198 h g s i
    ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) hs matrix_linear_eq_zero_lem_1390 (matrix_linear_eq_zero_of_prime_lem_10 _ h0) (matrix_linear_eq_zero_of_prime_lem_10 _ h_eq_hyp_7176) hg0 hgh
    (fun l hl => ⟨hgi l (matrix_linear_ne_zero_of_prime_lem_2 hl), h_cont_hyp_126 l (matrix_linear_ne_zero_of_prime_lem_2 hl)⟩) h_step_hyp_20834 hfix
  rw [supp_deg_mem_lem] at abelian_heights_le_lem_94
  have h_step_hyp_23526 : MatrixLinearNs1468 (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) (m + 1 - j)) := .inl (submodule_eq_lem_286 _ _)
  have h_step_hyp_56748 : MatrixLinearNs1468 (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_step_hyp_23784 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (artin_galois_eq_lem_1890 hφ) e1
  replace e2 := congrArg (artin_galois_eq_lem_1890 hφ) e2
  simp only [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150] at e1 e2
  rw [← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, ← artin_galois_eq_lem_1890, link _ h_step_hyp_23526, link _ h_step_hyp_56748] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_step_hyp_60614 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [abelian_heights_le_lem_94] at e1
  refine h_step_hyp_50058 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n mvpoly_poly_ideal_exists_lem_42 hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_step_hyp_60614 p W h).2 n _ (hfix _ mvpoly_poly_ideal_exists_lem_42) (hfix _ hdn)
      (h_step_hyp_4296 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n matrix_linear_eventually_lem_124 mvpoly_poly_ideal_exists_lem_42 hdn)
  · exact h_step_hyp_4296 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_step_hyp_23588 mvpoly_poly_ideal_exists_lem_42 hdn

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
