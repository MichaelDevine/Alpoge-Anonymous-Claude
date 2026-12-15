module

public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.CoreArithmetic.CoreArithmeticNs368CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs3014CardEq624

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2352
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

def artinGaloisDef_1100 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def artinGaloisDef_628 (F : E.ArtinGaloisNs662) (j : ℕ) := fun ω => (F.X.tensor_liouville_le_lem_2 (j + 1) ω, F.X.V ω, F.X.A ω)

theorem artin_galois_eq_lem_7608 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_1100 F C j) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_628 F j) := by
  have h1 := Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.core_arithmetic_eq_lem_8260 F.X j hj
  have h2 := Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.core_arithmetic_eq_lem_4686 F.X j hj
  have hH := Local2.CoreArithmeticNs3248.CoreArithmeticNs2822.core_arithmetic_eq_lem_24506 F.X
  apply convex_measure_eq_lem_5488
  · intro ω ω' h
    simp only [artinGaloisDef_628, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have coreArithmeticDef_776 := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have polynomialRingsDef_244 := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [artinGaloisDef_1100, Prod.mk.injEq]
    exact ⟨e2.1, coreArithmeticDef_776, polynomialRingsDef_244⟩
  · intro ω ω' h
    simp only [artinGaloisDef_1100, Prod.mk.injEq] at h
    have h_eq_hyp_378 := h_le_hyp_4984 ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at h_eq_hyp_378
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, h_eq_hyp_378⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [artinGaloisDef_628, Prod.mk.injEq]
    exact e1

theorem artin_galois_lt_lem_752 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hU : MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ i < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i) ∈ 𝒦) ∧ IsMvpolyPolyIdealEqZeroPred12 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ j) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_1100 F C j) = core_arithmetic_prop_lem_1546 (Finset.range (j + 1)) (fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i)) ⊞₂
        (core_arithmetic_prop_lem_1546 (Finset.range F.S.r) (fun i => IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W C) :=
  ArtinGaloisNs3014.artin_galois_lt_lem_652 F C hU hC h_le_hyp_4984

theorem artin_galois_eq_lem_2494 (F : E.ArtinGaloisNs662) {m : ℕ} (C : towerBound → Fin m)
    (hU : MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    artinGaloisDef_568 F ⊞₂ artinGaloisDef_1460 F C =
      core_arithmetic_prop_lem_1546 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_1100 F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, prop_fld_2190, h_step_hyp_18170, h_step_hyp_32818⟩ := artin_galois_lt_lem_752 F C hU hC h_le_hyp_4984
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.prop_fld_2094 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := CoreArithmeticNs368.core_arithmetic_eq_lem_4284 h hd he prop_fld_2190 F.σ F.val_fld_1466 h0
  have eT : artinGaloisDef_568 F = core_arithmetic_prop_lem_1546 (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold artinGaloisDef_568
    refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [h_step_hyp_18170 j j.isLt]
  have eA : artinGaloisDef_1460 F C = (core_arithmetic_prop_lem_1546 (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W C := by
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h fun i _ => h.smul _ _ (he i)]
    unfold artinGaloisDef_1460
    congr 1
    refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [h_step_hyp_32818 j hj']
  congr 2
  · exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem artin_galois_lt_lem_722 (F : E.ArtinGaloisNs662) :
    ∃ 𝒦 : Set E.w.W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) ∈ 𝒦) ∧
      IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ∈ 𝒦 ∧ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_628 F j) = IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, core_arithmetic_eq_lem_15176, ha⟩ := ArtinGaloisNs254.artin_galois_lt_lem_542 F
  refine ⟨𝒦, h, fun j hj => ?_, core_arithmetic_eq_lem_15176, ha, fun j _ => ArtinGaloisNs1802.artin_galois_eq_lem_990 F j⟩
  rw [ArtinGaloisNs1802.artin_galois_eq_lem_1778]
  exact hr j hj

theorem artin_galois_eq_lem_8332 (F : E.ArtinGaloisNs662) :
    artinGaloisDef_274 F = core_arithmetic_prop_lem_1546 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (artinGaloisDef_628 F j) := by
  obtain ⟨𝒦, h, hg, core_arithmetic_eq_lem_15176, ha, hsplit⟩ := artin_galois_lt_lem_722 F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.prop_fld_2094 j (F.r_eq ▸ hj)
  have hva : IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A ∈ 𝒦 := h.box _ core_arithmetic_eq_lem_15176 _ ha
  have hG : (core_arithmetic_prop_lem_1546 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26))
      ∈ 𝒦 := CoreArithmeticNs368.core_arithmetic_mem_lem_430 h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) F.X.IsAbsLePred26) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V ⊞₂ IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), convex_measure_eq_lem_5054],
    CombinatoricsGraphVarNs.convex_measure_eq_lem_5844 h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    CoreArithmeticNs368.sum_mem_lem_1430 h hva, Finset.range_eq_Ico, CoreArithmeticNs368.sum_mem_lem_2082 F.σ F.val_fld_1466 h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold artinGaloisDef_274 ArtinGaloisNs662.polyMatrixProdDef SchemesCurvesNs564.prodDef_2
  rw [← F.r_eq, convex_measure_eq_lem_5054]
  exact h.convex_measure_eq_lem_18 hG (h.smul _ _ core_arithmetic_eq_lem_15176) (h.smul _ _ ha)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2352

end
