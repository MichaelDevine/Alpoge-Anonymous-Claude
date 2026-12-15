module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLocal2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart50
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55
import Proofs.CoreArithmetic.PlacedTensorLiouvilleModelCoreArithmetic804Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart29
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

namespace Full

private theorem convex_measure_eq_lem_2310 (Z : Full) {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (β β' : ℝ) :
    Z.J (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β') = ((Z.F x).convex_measure_eq_lem_126 β ⊔ (Z.F x').convex_measure_eq_lem_126 β').integrable_integral_eq_of_tendsto_lem := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 (WittSubspaceNs1120.IsCoreArithmeticEqPred2 x β x' β').v := fun _ => ⟨false, fun _ => by simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2]⟩
  rw [← Z.rep.deg _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'), convex_measure_eq_lem_5310, sum_le_lem_1168 Z.rep.mass core_arithmetic_eq_lem_15176,
    convex_measure_eq_lem_732 Z.rep.mass core_arithmetic_eq_lem_15176]
  congr 1 with b
  simp [convex_measure_eq_lem_560, matrixDef_148, iSup_bool_eq, WittSubspaceNs1120.IsCoreArithmeticEqPred2, CoreArithmeticNs170.Sub.matrix_eq_lem_2682, sup_comm]

namespace Local2
variable {Z : Full} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ

private theorem convex_measure_eq_lem_2022 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) : D.primePrimeDef_18.ConvexMeasureNs2106 (Z.F x) (D.R.U x) := by
  simpa only [ConvexMeasureNs1244.ConvexMeasureNs2106, D.prop_fld_1960 x _ hx] using
    D.R.convex_measure_eq_lem_6252 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) hx

private theorem convex_measure_eq_lem_5898 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (β β' : ℝ) :
    D.R.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (D.R.T.tensorPower (-β) (D.R.U x) ⊔ D.R.T.tensorPower (-β') (D.R.U x')) =
      ((Z.F x).convex_measure_eq_lem_126 β ⊔ (Z.F x').convex_measure_eq_lem_126 β').integrable_integral_eq_of_tendsto_lem := by
  rw [← convex_measure_eq_lem_2310 Z hx hx', Z.model.sum_eq_lem_44.witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hx hx', ← Z.convex_measure_eq_of_prime_lem_54 hℓ D.R hx hx',
    ← (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_23144 hx hx', ← D.R.value _ (WittSubspaceNs1120.abs_eq_lem_616 hx hx' β β'),
    CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1188]
  simp [WittSubspaceNs1120.IsCoreArithmeticEqPred2, CoreArithmeticNs170.Sub.matrix_eq_lem_2682]

private theorem convex_measure_le_lem_1624 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (b b' t : ℝ) :
    D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.expDef_6 x b t ⊔ D.R.expDef_6 x' b' t := by
  obtain ⟨ξ, h_ne_zero_hyp_416⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, h_ne_zero_hyp_416]
    positivity
  have step_eq : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.CombinatoricsGraphNs34 → ∀ c,
      (Z.F (z.tensorLiouvilleDef_6 (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← h_ne_zero_hyp_416, Z.rep.convex_measure_eq_lem_3224 convex_measure_eq_lem_7592 Z.model hz hξ, FilteredRingGrading.convex_measure_eq_lem_7182 hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := convex_measure_eq_lem_7592.scale hx (Real.exp_pos t)
  have hX' := convex_measure_eq_lem_7592.scale hx' (Real.exp_pos t)
  have h := ((convex_measure_eq_lem_2022 hℓ D hX).convex_measure_eq_lem_126 (-(Real.exp t * b))).convex_measure_le_lem_1414 Z.rep.mass
    ((convex_measure_eq_lem_2022 hℓ D hX').convex_measure_eq_lem_126 (-(Real.exp t * b'))) (convex_measure_eq_lem_5898 hℓ D hX hX' _ _).ge
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem convex_measure_eq_lem_3776 {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (b φ : ℝ) :
    D.R.T.toCoreArithmeticNs3730.MatrixLinearExpansionNs atTop (D.R.expDef_6 x b) fun _ => D.R.T.coreArithmeticDef_804 φ (D.R.convex_measure_eq_lem_4730 x b) := by
  exact (Closed2.tendsto_eq_lem_182 (fun t => (D.R.T.C Unit).inf_mem
      (Closed2.matrix_mem_lem_262 D.R.T.o ▸ Closed2.convex_measure_le_lem_3976)
      (D.R.T.submodule_lt_lem_10 _ _ (D.R.mem _ (convex_measure_eq_lem_7592.scale hx (Real.exp_pos t)))))
    (D.R.exp_eq_lem_8 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350
    (Z.matrix_prime_eq_lem hℓ D.R) hx b)).2 φ

theorem convex_measure_eq_lem_7610 {x x' : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.CombinatoricsGraphNs34) (hx' : x'.CombinatoricsGraphNs34) (b b' : ℝ) :
    D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x).step b) ⊔ D.primePrimeDef_18.IsPolynomialRingsExistsPred102 ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.primePrimeDef_18.IsPolynomialRingsExistsPred102.monotone.le_map_sup _ _)
  rw [D.prop_fld_1960 x b hx, D.prop_fld_1960 x' b' hx']
  have h_mem_hyp_3566 : ∀ {z : ConvexMeasureNs406 CombinatoricsGraphNs16}, z.CombinatoricsGraphNs34 → ∀ c, D.R.convex_measure_eq_lem_4730 z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.convex_measure_eq_lem_5324 convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350 (Z.matrix_prime_eq_lem hℓ D.R) hz c).1.1
  refine Closed2.convex_measure_le_lem_3230 (D.primePrimeDef_18.pure _).1.1 ((D.R.T.C Unit).sup_mem (h_mem_hyp_3566 hx b) (h_mem_hyp_3566 hx' b'))
    fun φ => CoreArithmeticNs3872.core_arithmetic_le_lem_884 D.R.T.toCoreArithmeticNs3872 (l := atTop)
      (((convex_measure_eq_lem_3776 hℓ D hx b φ).abs_eq_lem_14 (convex_measure_eq_lem_3776 hℓ D hx' b' φ)).mono
    (.of_forall (convex_measure_le_lem_1624 hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem convex_measure_eq_of_matrix_lem_36 {m : ℕ} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ) (h : ∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) :
    D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => D.R.convex_measure_eq_lem_4730 (c.pow (x i)) (a i)) =
      D.R.T.artinGaloisDef_56 (CoreArithmeticNs170.Sub.submodule_abs_le_of_matrix_lem v fun i => D.R.convex_measure_eq_lem_4730 (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → ConvexMeasureNs406 CombinatoricsGraphNs16 :=
      fun o => o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun i => ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i))
  let x₁ : Option κ → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun o => o.elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun i => c.pow (x i)
  have key := D.R.convex_measure_prop_of_matrix_lem convex_measure_eq_lem_7592 (Z.model.convex_measure_eq_of_prime_lem_4 hℓ).witt_subspace_eq_of_mvpoly_poly_lem_350
    (Z.matrix_prime_eq_lem hℓ D.R) x₀ x₁ (fun o => o.rec convex_measure_eq_lem_7592.zero fun i => (c.convex_measure_eq_lem_7032 (h i)).2)
    (fun o => o.rec convex_measure_eq_lem_7592.zero fun i => (c.convex_measure_eq_lem_7032 (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16 := fun i j => ((a' i).elim ConvexMeasureNs406.mvpoly_poly_eq_lem_20 fun k => x k j).tensorLiouvilleDef_6 (ξ i)
  have hy : ∀ i j, (y i j).ConvexMeasureNs1992 (c.I j) := fun i j => by
    refine .tensorLiouvilleDef_6 ?_ (hξ i)
    cases a' i
    exacts [ConvexMeasureNs406.combinatorics_graph_prop_lem_654, h _ j]
  have e : ∀ i, (x₁ (a' i)).tensorLiouvilleDef_6 (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).tensorLiouvilleDef_6 (ξ i) = ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, ConvexMeasureNs406.convex_measure_lt_lem_300 (hξ i), c.convex_measure_eq_lem_78, c.convex_measure_eq_lem_2150 (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.prime_fld_2 ℓ hℓ c v' y β hv' hy
end Local2
end Full

end PlacedTensorLiouville
