module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_lem_9926 {p : h.W.M.F} (hp : ConvexMeasureConeNs18 p) (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 h.W p := by
  haveI := h.artin_galois_eq_lem_1964
  have h0 : ConvexMeasureConeNs26 (∅ : Finset CombinatoricsGraphNs16) p := fun g _ _ _ => hp g
  have := h0.IsTensorLiouvilleLtPred (W := h.W) (Finset.disjoint_empty_right I)
  simpa [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6] using this

theorem artin_galois_prop_of_disjoint_lem {I J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : ConvexMeasureConeNs26 J u) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 h.W u := by
  haveI := h.artin_galois_eq_lem_1964
  have := hu.IsTensorLiouvilleLtPred (W := h.W) hIJ
  simpa [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6] using this

theorem abs_eq_lem_442 {I : Finset CombinatoricsGraphNs16} {u : h.W.M.F} (hu : ConvexMeasureConeNs26 I u) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 u := by
  simpa [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6] using hu

theorem abs_prop_lem_24 (I : Finset CombinatoricsGraphNs16) :
    ConvexMeasureConeNs22 {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y} := by
  have hc := (closed_abs_eq_lem_8 (X := h.W.M.F) (WittSubspaceNs122.core_arithmetic_le_lem_6 I)).1
  obtain ⟨_, hb, hs⟩ := h.convex_measure_prop_lem_88
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem abs_eq_lem_1422 : CoreArithmeticNs488 {y : h.W.M.F | ConvexMeasureConeNs18 y} := by
  have hc := (closed_abs_eq_lem (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [convex_measure_eq_lem_500, (h.artin_galois_eq_lem_1158 z hz x y).1, convex_measure_eq_lem_500 x z, convex_measure_eq_lem_500 y z]

theorem abs_mem_lem_400 {I : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 I x) :
    h.matrixMatrixDef_14 x ∈ {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y} ∧ ConvexMeasureConeNs18 (absDef_564 x) ∧ x = h.matrixMatrixDef_14 x ⊞₂ absDef_564 x :=
  ⟨⟨(h.artin_galois_eq_lem_2322 x).1, h.abs_eq_lem_442 ((h.artin_galois_prop_lem_206 x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.artin_galois_eq_lem_348 x x 0 1).1, (h.artin_galois_eq_lem_2322 x).2.1⟩

theorem artin_galois_prop_lem_18 (I J : Finset CombinatoricsGraphNs16) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : ConvexMeasureConeNs26 I x)
    (hx' : ConvexMeasureConeNs26 I x') (hu : ConvexMeasureConeNs26 J u) (hu' : ConvexMeasureConeNs26 J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ tensorLiouvilleDef_126 x u = tensorLiouvilleDef_126 (absDef_564 x) (absDef_564 u) ∧
      tensorLiouvilleDef_126 (x ⊞₂ u) (x' ⊞₂ u') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 u u' + tensorLiouvilleDef_126 (absDef_564 x) (absDef_564 u') + tensorLiouvilleDef_126 (absDef_564 x') (absDef_564 u) := by
  haveI := h.artin_galois_eq_lem_1964
  have hJI : Disjoint J I := hIJ.symm
  set matrixLinearDef_1158 := {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y}
  set h_step_hyp_33634 := {y : h.W.M.F | ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 J).ArtinGaloisNs2186 y}
  have artinGaloisDef_324 : ConvexMeasureConeNs22 matrixLinearDef_1158 := h.abs_prop_lem_24 I
  have linearRecurrenceDef_38 : ConvexMeasureConeNs22 h_step_hyp_33634 := h.abs_prop_lem_24 J
  have artinGaloisDef_232 : ∀ y ∈ matrixLinearDef_1158, ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y := fun y hy => hy
  have polynomialRingsDef_988 : ∀ y ∈ h_step_hyp_33634, ConvexMeasureConeNs14 y ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 J).ArtinGaloisNs2186 y := fun y hy => hy
  obtain ⟨h_step_hyp_48672, h_step_hyp_46122, ex⟩ := h.abs_mem_lem_400 hx
  obtain ⟨h_step_hyp_31748, h_step_hyp_17108, ex'⟩ := h.abs_mem_lem_400 hx'
  obtain ⟨h_step_hyp_35180, h_step_hyp_516, norm_sum_le_lem_4⟩ := h.abs_mem_lem_400 hu
  obtain ⟨h_step_hyp_12910, h_step_hyp_32576, h_step_hyp_26254⟩ := h.abs_mem_lem_400 hu'
  set convexMeasureDef_866 := h.matrixMatrixDef_14 x
  set h_eq_hyp_6274 := h.matrixMatrixDef_14 x'
  set finrank_exists_lem_34 := h.matrixMatrixDef_14 u
  set h_eq_hyp_992 := h.matrixMatrixDef_14 u'
  set polynomialRingsDef_452 := absDef_564 x
  set h_eq_hyp_2506 := absDef_564 x'
  set pu := absDef_564 u
  set pu' := absDef_564 u'
  have h_step_hyp_8252 := fun {p : h.W.M.F} (hp : ConvexMeasureConeNs18 p) => h.artin_galois_eq_lem_9926 hp I
  have artinGaloisDef_392 := fun {p : h.W.M.F} (hp : ConvexMeasureConeNs18 p) => h.artin_galois_eq_lem_9926 hp J
  have h_eq_hyp_376 := (closed_abs_eq_lem_14 (W := h.W) (WittSubspaceNs122.core_arithmetic_le_lem_6 I).I).1
  have h_eq_hyp_3284 := (closed_abs_eq_lem_14 (W := h.W) (WittSubspaceNs122.core_arithmetic_le_lem_6 J).I).1
  have h_step_hyp_45876 : ∀ y y' : h.W.M.F, (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 h.W y → (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 h.W y' →
      (WittSubspaceNs122.core_arithmetic_le_lem_6 I).MatrixLinearNs2764 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul] at hy hy' ⊢
    exact h_eq_hyp_376.box y hy y' hy'
  have h_step_hyp_2802 : ∀ y y' : h.W.M.F, (WittSubspaceNs122.core_arithmetic_le_lem_6 J).MatrixLinearNs2764 h.W y → (WittSubspaceNs122.core_arithmetic_le_lem_6 J).MatrixLinearNs2764 h.W y' →
      (WittSubspaceNs122.core_arithmetic_le_lem_6 J).MatrixLinearNs2764 h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul] at hy hy' ⊢
    exact h_eq_hyp_3284.box y hy y' hy'
  have h_step_hyp_29036 := h.artin_galois_prop_of_disjoint_lem hIJ hu
  have h_eq_hyp_9672 := h.artin_galois_prop_of_disjoint_lem hIJ hu'
  have F := h.abs_eq_lem_1422
  have h_step_hyp_3580 : ∀ a b : h.W.M.F, ConvexMeasureConeNs18 a → ConvexMeasureConeNs18 b → ConvexMeasureConeNs18 (a ⊞₂ b) := fun a b ha hb =>
    (closed_abs_eq_lem (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = convexMeasureDef_866 ⊞₂ (polynomialRingsDef_452 ⊞₂ u) := by
    rw [(convex_measure_eq_lem_6892 h_step_hyp_48672.1 h_step_hyp_48672.2 (h_step_hyp_8252 h_step_hyp_46122) h_step_hyp_29036).2, ← ex]
  have A2 : x' ⊞₂ u' = h_eq_hyp_6274 ⊞₂ (h_eq_hyp_2506 ⊞₂ u') := by
    rw [(convex_measure_eq_lem_6892 h_step_hyp_31748.1 h_step_hyp_31748.2 (h_step_hyp_8252 h_step_hyp_17108) h_eq_hyp_9672).2, ← ex']
  have B := convex_measure_eq_lem_2246 artinGaloisDef_324 artinGaloisDef_232 h_step_hyp_48672 h_step_hyp_31748 (h_step_hyp_45876 _ _ (h_step_hyp_8252 h_step_hyp_46122) h_step_hyp_29036) (h_step_hyp_45876 _ _ (h_step_hyp_8252 h_step_hyp_17108) h_eq_hyp_9672)
  rw [← A1, ← A2] at B
  have C := convex_measure_eq_lem_2246 artinGaloisDef_324 artinGaloisDef_232 h_step_hyp_48672 h_step_hyp_31748 (h_step_hyp_8252 h_step_hyp_46122) (h_step_hyp_8252 h_step_hyp_17108)
  rw [← ex, ← ex'] at C
  have D1 : polynomialRingsDef_452 ⊞₂ u = finrank_exists_lem_34 ⊞₂ (pu ⊞₂ polynomialRingsDef_452) := by
    rw [(convex_measure_eq_lem_6892 h_step_hyp_35180.1 h_step_hyp_35180.2 (artinGaloisDef_392 h_step_hyp_516) (artinGaloisDef_392 h_step_hyp_46122)).2, ← norm_sum_le_lem_4, convex_measure_eq_lem_5090]
  have D2 : h_eq_hyp_2506 ⊞₂ u' = h_eq_hyp_992 ⊞₂ (pu' ⊞₂ h_eq_hyp_2506) := by
    rw [(convex_measure_eq_lem_6892 h_step_hyp_12910.1 h_step_hyp_12910.2 (artinGaloisDef_392 h_step_hyp_32576) (artinGaloisDef_392 h_step_hyp_17108)).2, ← h_step_hyp_26254, convex_measure_eq_lem_5090]
  have D := convex_measure_eq_lem_2246 linearRecurrenceDef_38 polynomialRingsDef_988 h_step_hyp_35180 h_step_hyp_12910 (artinGaloisDef_392 (h_step_hyp_3580 _ _ h_step_hyp_516 h_step_hyp_46122)) (artinGaloisDef_392 (h_step_hyp_3580 _ _ h_step_hyp_32576 h_step_hyp_17108))
  rw [← D1, ← D2] at D
  have E := convex_measure_eq_lem_2246 linearRecurrenceDef_38 polynomialRingsDef_988 h_step_hyp_35180 h_step_hyp_12910 (artinGaloisDef_392 h_step_hyp_516) (artinGaloisDef_392 h_step_hyp_32576)
  rw [← norm_sum_le_lem_4, ← h_step_hyp_26254] at E
  have h_step_hyp_5008 : tensorLiouvilleDef_126 (pu ⊞₂ polynomialRingsDef_452) (pu' ⊞₂ h_eq_hyp_2506) = tensorLiouvilleDef_126 pu pu' + tensorLiouvilleDef_126 pu h_eq_hyp_2506 + (tensorLiouvilleDef_126 polynomialRingsDef_452 pu' + tensorLiouvilleDef_126 polynomialRingsDef_452 h_eq_hyp_2506) := by
    rw [F.add _ h_step_hyp_32576 _ h_step_hyp_17108 _ (h_step_hyp_3580 _ _ h_step_hyp_516 h_step_hyp_46122), convex_measure_eq_lem_500 (pu ⊞₂ polynomialRingsDef_452) pu', convex_measure_eq_lem_500 (pu ⊞₂ polynomialRingsDef_452) h_eq_hyp_2506,
      F.add _ h_step_hyp_516 _ h_step_hyp_46122 _ h_step_hyp_32576, F.add _ h_step_hyp_516 _ h_step_hyp_46122 _ h_step_hyp_17108, convex_measure_eq_lem_500 pu' pu, convex_measure_eq_lem_500 pu' polynomialRingsDef_452,
      convex_measure_eq_lem_500 h_eq_hyp_2506 pu, convex_measure_eq_lem_500 h_eq_hyp_2506 polynomialRingsDef_452]
    ring
  have h_eq_hyp_3264 : (pu ⊞₂ polynomialRingsDef_452) ⊞₂ (pu' ⊞₂ h_eq_hyp_2506) = (pu ⊞₂ pu') ⊞₂ (polynomialRingsDef_452 ⊞₂ h_eq_hyp_2506) := by
    rw [CoreArithmeticNs488.convex_measure_eq_lem_18 F h_step_hyp_516 h_step_hyp_46122 (h_step_hyp_3580 _ _ h_step_hyp_32576 h_step_hyp_17108), ← CoreArithmeticNs488.convex_measure_eq_lem_18 F h_step_hyp_46122 h_step_hyp_32576 h_step_hyp_17108,
      convex_measure_eq_lem_5090 polynomialRingsDef_452 pu', CoreArithmeticNs488.convex_measure_eq_lem_18 F h_step_hyp_32576 h_step_hyp_46122 h_step_hyp_17108, ← CoreArithmeticNs488.convex_measure_eq_lem_18 F h_step_hyp_516 h_step_hyp_32576 (h_step_hyp_3580 _ _ h_step_hyp_46122 h_step_hyp_17108)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have h_eq_hyp_7900 := artinGaloisDef_324.box _ h_step_hyp_48672 _ h_step_hyp_31748
    have h_eq_hyp_7000 := linearRecurrenceDef_38.box _ h_step_hyp_35180 _ h_step_hyp_12910
    rw [B.2.2, C.2.2, (convex_measure_eq_lem_6892 h_eq_hyp_7900.1 h_eq_hyp_7900.2 (h_step_hyp_8252 (h_step_hyp_3580 _ _ h_step_hyp_46122 h_step_hyp_17108))
        (h_step_hyp_45876 _ _ h_step_hyp_29036 h_eq_hyp_9672)).2.symm]
    congr 1
    rw [D.2.2, h_eq_hyp_3264, convex_measure_eq_lem_5090 (polynomialRingsDef_452 ⊞₂ h_eq_hyp_2506), E.2.2,
      (convex_measure_eq_lem_6892 h_eq_hyp_7000.1 h_eq_hyp_7000.2 (artinGaloisDef_392 (h_step_hyp_3580 _ _ h_step_hyp_516 h_step_hyp_32576)) (artinGaloisDef_392 (h_step_hyp_3580 _ _ h_step_hyp_46122 h_step_hyp_17108))).2]
  ·
    have mvpoly_poly_eq_lem_1986 := (convex_measure_eq_lem_2246 artinGaloisDef_324 artinGaloisDef_232 h_step_hyp_48672 artinGaloisDef_324.zero (h_step_hyp_8252 h_step_hyp_46122) h_step_hyp_29036).2.1
    rw [← ex, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 := (convex_measure_eq_lem_2246 linearRecurrenceDef_38 polynomialRingsDef_988 h_step_hyp_35180 linearRecurrenceDef_38.zero (artinGaloisDef_392 h_step_hyp_516) (artinGaloisDef_392 h_step_hyp_46122)).2.1
    rw [← norm_sum_le_lem_4, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, zero_add] at polynomial_rings_eq_lem_4406
    rw [mvpoly_poly_eq_lem_1986, convex_measure_eq_lem_500 polynomialRingsDef_452 u, polynomial_rings_eq_lem_4406, convex_measure_eq_lem_500 pu polynomialRingsDef_452]
  ·
    rw [B.2.1, D.2.1, h_step_hyp_5008, C.2.1, E.2.1, convex_measure_eq_lem_500 h_eq_hyp_2506 pu]
    ring

end Ext

end AnalyticZeroFree.Field
