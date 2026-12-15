module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1644
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSystemMatrixLinearEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart18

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
    (convex_measure_nonempty_lem_10 m.mass (m.prod.mvpoly_poly_val_le_lem hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) (m.convex_measure_eq_zero_lem_860 I)
      (m.convex_measure_eq_zero_lem_860 I') (m.convex_measure_eq_zero_lem_400 I) (m.convex_measure_eq_zero_lem_400 I') (m.convex_measure_eq_zero_lem_990 hI) (m.convex_measure_eq_zero_lem_990 hI') n (by positivity)).some
  let Q : ConvexMeasureNs406 CombinatoricsGraphNs16 → Prop := fun x => x.ConvexMeasureNs1992 I ∨ x.ConvexMeasureNs1992 I'
  have chain : ∀ {x : ConvexMeasureNs406 CombinatoricsGraphNs16} {I₀}, x.ConvexMeasureNs1992 I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).Chain2 :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.convex_measure_eq_lem_2282
  refine core_arithmetic_prop_of_tendsto_lem_6 (l := atTop) (U := fun n => convexMeasureDef_612 Q (approx (B n))) (V := convexMeasureDef_612 Q F)
    (r.tendsto_eq_lem_80 convex_measure_eq_lem_7592 h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl ConvexMeasureNs406.combinatorics_graph_prop_lem_654)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => convex_measure_eq_zero_lem_998 (B n))
      (matrix_eq_zero_lem_168.tendsto_eq_of_disjoint_lem hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.ConvexMeasureNs1992 I) (p' := fun a => a.1.1.ConvexMeasureNs1992 I')
    (fun a ha => (chain ha).mono fun n hn => disjoint_eq_lem_68 (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => convex_measure_prop_of_disjoint_lem_4 (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem ConvexMeasureNs94.core_arithmetic_eq_lem_23380 : ConvexMeasureNs808 ConvexMeasureNs406.CombinatoricsGraphNs34 F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite CombinatoricsGraphNs16 := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have submodule_mem_lem_284 : ∀ (I : Finset CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16), ∀ U ∈ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F I,
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.convex_measure_eq_lem_60 (Finset.subset_insert n I), rfl⟩
  refine matrix_eq_zero_lem_168.core_arithmetic_prop_of_disjoint_lem h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (submodule_mem_lem_284 I n)) (hT.mono (submodule_mem_lem_284 I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end ConvexMeasureNs2058
end PlacedTensorLiouville
