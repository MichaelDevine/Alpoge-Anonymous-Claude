module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterNnrealLe7
public import Proofs.Measure.MeasureTendstoEventually18
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Finset.NnrealFinset20
public import Proofs.Finset.SubgroupFinsetIff
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_1256

theorem aux_eq_lem_7917 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : ℕ → X) :
    ∀ N, aux_sym_1256.aux_sym_5842 u N = aux_sym_10020.aux_sym_5842 u N
  | 0 => rfl
  | N + 1 => by rw [aux_sym_1256.aux_sym_5842, aux_sym_10020.aux_sym_5842, aux_eq_lem_7917 u N]

theorem eq_zero_of_finset_lem_18 {A : aux_sym_279} {I I' : Finset aux_sym_247} {y : A.M.F} {x : aux_sym_1917 aux_sym_247}
    (hy : AuxNs6681 I y) (hx : x.AuxNs6217 I') (hxp : x.AuxNs392) (hd : Disjoint I I') : aux_sym_6129 y (A.F x) = 0 := by
  rw [aux_sym_876]
  exact eq_zero_of_finset_lem_24 (W := A.toAuxStruct53) hd.symm (aux_lem_3602 hxp) (of_finset_lem_295 hx) hy

theorem le_of_finset_lem_145 {A : aux_sym_279} (P : Nat.Primes) {I I' : Finset aux_sym_247} {y : A.M.F} {x : aux_sym_1917 aux_sym_247}
    (hy : AuxNs6681 I y) (hx : x.AuxNs6217 I') (hxp : x.AuxNs392) (hd : Disjoint I I') :
    aux_sym_6129 ((A.res P).F x) (A.auxDef_6224 P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := aux_lem_8330 hd ∅
  have hfix : ∀ i, σ i • A.auxDef_6224 P y = A.auxDef_6224 P y := by
    intro i
    rw [← aux_eq_lem_8263]
    congr 1
    refine hy (σ i) (I' ∪ J i) (AuxNs4454.renaming (hc.aux_sym_8974 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.aux_sym_2695 i)).symm
  have hip : ∀ i, aux_sym_6129 (σ i • (A.res P).F x) (A.auxDef_6224 P y) = aux_sym_6129 ((A.res P).F x) (A.auxDef_6224 P y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_13580]
  have hc' : AuxNs6822 ∅ I' σ J :=
    { fld_963 := Finset.disjoint_empty_left _
      aux_sym_8974 := hc.aux_sym_8974
      aux_sym_2695 := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.aux_sym_2695 k)
      aux_sym_9193 := hc.aux_sym_9193 }
  refine aux_le_lem_9818 (D := aux_sym_2804 ((A.res P).F x) * aux_sym_2804 (A.auxDef_6224 P y)) fun N hN => ?_
  have hsum := finset_sum_le_lem_106 (fun i => σ i • (A.res P).F x) N (A.auxDef_6224 P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [aux_eq_lem_14868] at hsum
  have hn := aux_le_lem_1232 (X := (A.res P).M.F) hc' (aux_lem_3602 (W := A.res P) hxp)
    (of_finset_lem_295 (W := A.res P) hx) hN
  calc (N : ℝ) * aux_sym_6129 ((A.res P).F x) (A.auxDef_6224 P y)
      ≤ aux_sym_6129 (aux_sym_10020.aux_sym_5842 (fun i => σ i • (A.res P).F x) N) (A.auxDef_6224 P y) := hsum
    _ ≤ aux_sym_2804 (aux_sym_10020.aux_sym_5842 (fun i => σ i • (A.res P).F x) N) * aux_sym_2804 (A.auxDef_6224 P y) := (le_abs_self _).trans (aux_le_lem_2748 _ _)
    _ ≤ aux_sym_2804 ((A.res P).F x) * √N * aux_sym_2804 (A.auxDef_6224 P y) := by
      rw [← aux_eq_lem_7917]
      exact mul_le_mul_of_nonneg_right hn (by unfold aux_sym_2804; exact dist_nonneg)
    _ = aux_sym_2804 ((A.res P).F x) * aux_sym_2804 (A.auxDef_6224 P y) * √N := by ring

theorem aux_eq_lem_11759 {A : aux_sym_279} (P : Nat.Primes) {y z : A.M.F} (h0 : aux_sym_6129 y z = 0)
    (h1 : aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) = 0) : A.auxDef_6224 P (y ⊞₂ z) = A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z := by
  have hdist : dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) = dist y z := by
    have h2 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P z) ^ 2 = dist y z ^ 2 := by
      rw [dist_lem, dist_lem, aux_sym_279.aux_eq_lem_7953, aux_sym_279.aux_eq_lem_7953, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact eq_of_dist_nnreal_lem_2 (aux_sym_279.aux_lem_20003 P) (aux_sym_279.eq_of_nnreal_lem_449 P) hdist

theorem eq_zero_of_finset_lem_43 {A : aux_sym_279} (P : Nat.Primes) {I I' : Finset aux_sym_247} {y : A.M.F} {x : aux_sym_1917 aux_sym_247}
    (hy : AuxNs6681 I y) (hc : y.aux_sym_181 = 0) (hx : x.AuxNs6217 I') (hxp : x.AuxNs392) (hd : Disjoint I I') :
    aux_sym_6129 (A.auxDef_6224 P y) ((A.res P).F x) = 0 ∧ A.auxDef_6224 P (y ⊞₂ A.F x) = A.auxDef_6224 P y ⊞₂ (A.res P).F x := by
  have h0 : aux_sym_6129 y (A.F x) = 0 := eq_zero_of_finset_lem_18 hy hx hxp hd
  have hip : aux_sym_6129 (A.auxDef_6224 P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [aux_sym_876]
      exact le_of_finset_lem_145 P hy hx hxp hd
    · have := aux_sym_279.aux_le_lem_2150 P y (A.F x)
      rwa [h0, aux_sym_279.aux_eq_lem_1852 P hxp] at this
  refine ⟨hip, ?_⟩
  rw [aux_eq_lem_11759 P h0 (by rwa [aux_sym_279.aux_eq_lem_1852 P hxp]), aux_sym_279.aux_eq_lem_1852 P hxp]

theorem aux_eq_lem_13357 {A : aux_sym_279} (P : Nat.Primes) {Γ Δ : Type} {X : aux_sym_1797 → Γ} {W : aux_sym_1797 → Δ} {y : A.M.F}
    (hy : aux_sym_34 X y) (hc : y.aux_sym_181 = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.auxDef_6224 P (y ⊞₂ c • aux_sym_9505 A.toAuxStruct53 W) = A.auxDef_6224 P y ⊞₂ c • aux_sym_9505 (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := AuxNs6234.aux_lem_24768 hind
  have h_step_28353 : Loc (aux_decl_574 g W) := ⟨I', hW'⟩
  have hon : (aux_sym_1917.F (Setoid.ker (aux_decl_574 g W))).AuxNs6217 I' := aux_sym_1917.aux_lem_28911 (aux_sym_1256.iff_of_finset_lem_54.1 hW')
  have h_step_13645 : (aux_sym_1917.F (Setoid.ker (aux_decl_574 g W))).AuxNs392 := aux_lem_15041 h_step_28353
  have h_step_21010 : AuxNs6681 I (g • y) := by
    intro h I'' h_step_55918 hdisj
    have h_step_1333 : aux_decl_574 (g⁻¹ * h * g) X = X := by
      rw [AuxNs811.aux_eq_lem_8772, AuxNs811.aux_eq_lem_8772, aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj.symm hX,
        AuxNs811.aux_eq_lem_7773]
    have := hy (g⁻¹ * h * g) h_step_1333
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have h_step_47938 : (g • y).aux_sym_181 = 0 := by rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_14757, hc]
  obtain ⟨h0, -⟩ := eq_zero_of_finset_lem_43 P h_step_21010 h_step_47938 hon h_step_13645 hd
  have hq : aux_sym_6129 (g • y) (A.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g W)))) = 0 := eq_zero_of_finset_lem_18 h_step_21010 hon h_step_13645 hd
  have key : A.auxDef_6224 P (g • y ⊞₂ c • aux_sym_9505 A.toAuxStruct53 (aux_decl_574 g W)) =
      A.auxDef_6224 P (g • y) ⊞₂ c • aux_sym_9505 (A.res P) (aux_decl_574 g W) := by
    have h_step_23599 : A.auxDef_6224 P (c • aux_sym_9505 A.toAuxStruct53 (aux_decl_574 g W)) = c • aux_sym_9505 (A.res P) (aux_decl_574 g W) := by
      rw [aux_sym_279.eq_of_nnreal_lem_449, aux_eq_lem_6944 P h_step_28353]
    rw [aux_eq_lem_11759 P ?_ ?_, h_step_23599]
    · simp only [aux_sym_9505, eq_of_nnreal_lem_359]
      rw [hq, mul_zero]
    · rw [h_step_23599]
      simp only [aux_sym_9505, eq_of_nnreal_lem_359]
      rw [h0, mul_zero]
  have h_step_14939 : ∀ {K : Type} [Field K] (V : AuxStruct53 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • aux_sym_9505 V (aux_decl_574 g W)) = u ⊞₂ c • aux_sym_9505 V W := by
    intro K _ V u
    rw [← aux_sym_7913 g hW, AuxStruct53.aux_eq_lem_22 V g⁻¹, AuxStruct53.aux_eq_lem_10995, AuxStruct53.eq_of_nnreal_lem_290]
    simp only [← AuxStruct53.aux_eq_lem_22, inv_smul_smul]
  rw [← h_step_14939 A.toAuxStruct53 y, aux_eq_lem_8263, key, aux_eq_lem_8263, h_step_14939 (A.res P)]

end aux_sym_9833
