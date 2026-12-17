module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Metric.DistNnrealFinsetEq7

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_11291 (w : AuxNs1686 L) (p : aux_sym_360 L) (g : auxDef_4947) (y : w.W.M.F) :
    w.auxDef_6224 p (g • y) = g • w.auxDef_6224 p y := by
  rw [AuxStruct53.aux_eq_lem_22 w.W, AuxStruct53.aux_eq_lem_22 (w.A.res p.1.P)]
  exact AuxStruct6.aux_lem_31005 w.toAuxStruct6 p g y

theorem eq_zero_of_finset_lem_5 (w : AuxNs1686 L) {I I' : Finset aux_sym_247} {y : w.W.M.F} {x : aux_sym_1917 aux_sym_247}
    (hy : AuxNs6681 I y) (hx : x.AuxNs6217 I') (hxp : x.AuxNs392) (hd : Disjoint I I') : aux_sym_6129 y (w.W.F x) = 0 := by
  haveI := w.toExt.aux_lem_6289
  rw [aux_sym_876]
  exact eq_zero_of_finset_lem_24 (W := w.W) hd.symm (aux_lem_3602 hxp) (of_finset_lem_295 hx) hy

theorem le_of_finset_lem_37 (w : AuxNs1686 L) (p : aux_sym_360 L) {I I' : Finset aux_sym_247} {y : w.W.M.F} {x : aux_sym_1917 aux_sym_247}
    (hy : AuxNs6681 I y) (hx : x.AuxNs6217 I') (hxp : x.AuxNs392) (hd : Disjoint I I') :
    aux_sym_6129 ((w.A.res p.1.P).F x) (w.auxDef_6224 p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := aux_lem_8330 hd ∅
  have hfix : ∀ i, σ i • w.auxDef_6224 p y = w.auxDef_6224 p y := by
    intro i
    rw [← aux_eq_lem_11291 w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (AuxNs4454.renaming (hc.aux_sym_8974 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.aux_sym_2695 i)).symm
  have hip : ∀ i, aux_sym_6129 (σ i • (w.A.res p.1.P).F x) (w.auxDef_6224 p y) = aux_sym_6129 ((w.A.res p.1.P).F x) (w.auxDef_6224 p y) := by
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
  refine aux_le_lem_9818 (D := aux_sym_2804 ((w.A.res p.1.P).F x) * aux_sym_2804 (w.auxDef_6224 p y)) fun N hN => ?_
  have hsum := finset_sum_le_lem_106 (fun i => σ i • (w.A.res p.1.P).F x) N (w.auxDef_6224 p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [aux_eq_lem_14868] at hsum
  have hn := aux_le_lem_1232 (X := (w.A.res p.1.P).M.F) hc' (aux_lem_3602 (W := w.A.res p.1.P) hxp)
    (of_finset_lem_295 (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * aux_sym_6129 ((w.A.res p.1.P).F x) (w.auxDef_6224 p y)
      ≤ aux_sym_6129 (aux_sym_10020.aux_sym_5842 (fun i => σ i • (w.A.res p.1.P).F x) N) (w.auxDef_6224 p y) := hsum
    _ ≤ aux_sym_2804 (aux_sym_10020.aux_sym_5842 (fun i => σ i • (w.A.res p.1.P).F x) N) * aux_sym_2804 (w.auxDef_6224 p y) :=
        (le_abs_self _).trans (aux_le_lem_2748 _ _)
    _ ≤ aux_sym_2804 ((w.A.res p.1.P).F x) * √N * aux_sym_2804 (w.auxDef_6224 p y) := by
      rw [← aux_eq_lem_7917]
      exact mul_le_mul_of_nonneg_right hn (by unfold aux_sym_2804; exact dist_nonneg)
    _ = aux_sym_2804 ((w.A.res p.1.P).F x) * aux_sym_2804 (w.auxDef_6224 p y) * √N := by ring

theorem aux_eq_lem_8860 (w : AuxNs1686 L) (p : aux_sym_360 L) {y z : w.W.M.F} (h0 : aux_sym_6129 y z = 0)
    (h1 : aux_sym_6129 (w.auxDef_6224 p y) (w.auxDef_6224 p z) = 0) : w.auxDef_6224 p (y ⊞₂ z) = w.auxDef_6224 p y ⊞₂ w.auxDef_6224 p z := by
  have hdist : dist (w.auxDef_6224 p y) (w.auxDef_6224 p z) = dist y z := by
    have h2 : dist (w.auxDef_6224 p y) (w.auxDef_6224 p z) ^ 2 = dist y z ^ 2 := by
      rw [dist_lem, dist_lem, (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p y).2, (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.auxDef_6224 p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using AuxStruct6.aux_lem_20003 w.toAuxStruct6 p a b
  exact eq_of_dist_nnreal_lem_2 hlip (fun a u => (w.res p).eq_of_nnreal_lem_449 a u) hdist

theorem aux_eq_lem_13357 (w : AuxNs1686 L) (p : aux_sym_360 L) {Γ Δ : Type} {aux_sym_3073 : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} {y : w.W.M.F}
    (hy : aux_sym_1256.aux_sym_34 aux_sym_3073 y) (hc : y.aux_sym_181 = 0) (hind : Indep aux_sym_3073 Z) (aux_sym_5944 : Loc Z) :
    w.auxDef_6224 p (y ⊞₂ aux_sym_9505 w.W Z) = w.auxDef_6224 p y ⊞₂ aux_sym_9505 (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := AuxNs6234.aux_lem_24768 hind
  have h_step_28353 : Loc (aux_decl_574 g Z) := ⟨I', hW'⟩
  have hon : (aux_sym_1917.F (Setoid.ker (aux_decl_574 g Z))).AuxNs6217 I' := aux_sym_1917.aux_lem_28911 (aux_sym_1256.iff_of_finset_lem_54.1 hW')
  have h_step_13645 : (aux_sym_1917.F (Setoid.ker (aux_decl_574 g Z))).AuxNs392 := aux_lem_15041 h_step_28353
  have h_step_21010 : AuxNs6681 I (g • y) := by
    intro h I'' h_step_55918 hdisj
    have h_step_1333 : aux_decl_574 (g⁻¹ * h * g) aux_sym_3073 = aux_sym_3073 := by
      rw [AuxNs811.aux_eq_lem_8772, AuxNs811.aux_eq_lem_8772, aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj.symm hX,
        AuxNs811.aux_eq_lem_7773]
    have := hy (g⁻¹ * h * g) h_step_1333
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : aux_sym_6129 (g • y) (w.W.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g Z)))) = 0 := eq_zero_of_finset_lem_5 w h_step_21010 hon h_step_13645 hd
  have h0 : aux_sym_6129 (w.auxDef_6224 p (g • y)) ((w.A.res p.1.P).F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [aux_sym_876]
      exact le_of_finset_lem_37 w p h_step_21010 hon h_step_13645 hd
    · have := (w.res p).aux_le_lem_2150 (g • y) (w.W.F (aux_sym_1917.F (Setoid.ker (aux_decl_574 g Z))))
      change aux_sym_6129 _ _ ≤ aux_sym_6129 (w.auxDef_6224 p _) (w.auxDef_6224 p _) at this
      rwa [hq, AuxStruct6.aux_eq_lem_9831 w.toAuxStruct6 p _ h_step_13645] at this
  have h_step_23599 : w.auxDef_6224 p (aux_sym_9505 w.W (aux_decl_574 g Z)) = aux_sym_9505 (w.A.res p.1.P) (aux_decl_574 g Z) := aux_eq_lem_6944 w.toAuxStruct6 p h_step_28353
  have key : w.auxDef_6224 p (g • y ⊞₂ aux_sym_9505 w.W (aux_decl_574 g Z)) = w.auxDef_6224 p (g • y) ⊞₂ aux_sym_9505 (w.A.res p.1.P) (aux_decl_574 g Z) := by
    rw [aux_eq_lem_8860 w p ?_ ?_, h_step_23599]
    · simpa only [aux_sym_9505] using hq
    · rw [h_step_23599]
      simpa only [aux_sym_9505] using h0
  have h_step_14939 : ∀ {K : Type} [Field K] (V : AuxStruct53 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ aux_sym_9505 V (aux_decl_574 g Z)) = u ⊞₂ aux_sym_9505 V Z := by
    intro K _ V u
    rw [← aux_sym_7913 g aux_sym_5944, AuxStruct53.aux_eq_lem_22 V g⁻¹, AuxStruct53.aux_eq_lem_10995]
    simp only [← AuxStruct53.aux_eq_lem_22, inv_smul_smul]
  rw [← h_step_14939 w.W y, aux_eq_lem_11291 w p, key, aux_eq_lem_11291 w p, h_step_14939 (w.A.res p.1.P)]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
