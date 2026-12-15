module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSystemMatrixLinearEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart30

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs826

namespace ConvexMeasureNs2058
variable {m : ConvexMeasureNs2058 CombinatoricsGraphNs16} {J : MatrixStruct66 CombinatoricsGraphNs16} {Δ : ℕ → MatrixStruct66 CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : m.ConvexMeasureNs94 J) (h : IsModel ConvexMeasureNs406.CombinatoricsGraphNs34 J Δ)
  {M : ConvexMeasureNs826.{0} ℚ} {F : ConvexMeasureNs406 CombinatoricsGraphNs16 → M.F} (r : CoreArithmeticNs42 ConvexMeasureNs406.CombinatoricsGraphNs34 J M F)
include matrix_eq_zero_lem_168 h r

theorem ConvexMeasureNs94.core_arithmetic_prop_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F I) ι S)
    (hT : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F I') κ T) : matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = matrixLinearDef_900 S * matrixLinearDef_900 T := by
  have B : ∀ n : ℕ, ConvexMeasureStruct66 (m.IsCombinatoricsGraphIffPred16 I) (m.IsCombinatoricsGraphIffPred16 I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    Classical.choice <| convex_measure_nonempty_lem_10 m.mass (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _)
      (m.convex_measure_eq_zero_lem_860 I) (m.convex_measure_eq_zero_lem_860 I') (m.convex_measure_eq_zero_lem_400 I) (m.convex_measure_eq_zero_lem_400 I') (m.convex_measure_eq_zero_lem_990 hI) (m.convex_measure_eq_zero_lem_990 hI') n
      (by positivity)
  refine core_arithmetic_prop_of_tendsto_lem_6 (l := atTop) (p := fun a => a.1.1.ConvexMeasureNs1992 I) (p' := fun a => a.1.1.ConvexMeasureNs1992 I')
    (fun w => r.tendsto_eq_lem_80 convex_measure_eq_lem_7592 h atTop (fun x => x.ConvexMeasureNs1992 I ∨ x.ConvexMeasureNs1992 I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl ConvexMeasureNs406.combinatorics_graph_prop_lem_654)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => convex_measure_eq_zero_lem_998 (B n))
      (fun s hs => matrix_eq_zero_lem_168.tendsto_eq_of_disjoint_lem hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.ConvexMeasureNs1992 I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.convex_measure_eq_lem_2282] with n hn
    exact disjoint_eq_lem_68 (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.ConvexMeasureNs1992 I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.convex_measure_eq_lem_2282] with n hn
    exact convex_measure_prop_of_disjoint_lem_4 (B n) hd hx (by simpa using hn) b
  · refine CoreArithmeticNs170.ConvexMeasureNs104.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine CoreArithmeticNs170.ConvexMeasureNs104.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem ConvexMeasureNs94.core_arithmetic_eq_lem_23380 : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : CombinatoricsGraphNs16, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : CombinatoricsGraphNs16, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset CombinatoricsGraphNs16} (c : CombinatoricsGraphNs16) {μ : Type} [Fintype μ] {X : M.Sub μ},
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F K) μ X → CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F (insert c K)) μ X :=
    fun c => CoreArithmeticNs170.ConvexMeasureNs104.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.convex_measure_eq_lem_60 (Finset.subset_insert c _), rfl⟩
  refine ConvexMeasureNs94.core_arithmetic_prop_of_disjoint_lem matrix_eq_zero_lem_168 h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end ConvexMeasureNs2058
end PlacedTensorLiouville
