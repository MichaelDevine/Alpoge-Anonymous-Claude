module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableDisjointIff
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart2
import Proofs.WittSubspace.ConvexMeasureNs1770AlgebraMatrixLinearNs2040
import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq76

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {ζ : Heights.SchemesCurvesNs758 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem combinatorics_graph_eq_zero_lem_18 {β : σ} {T : Finset σ} (h : β ∉ T) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T) = Pi.single β 1 + polynomial_rings_prop_of_mvpoly_poly_lem_412 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, e, h]
  · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, e]

namespace ArtinGaloisNs2300
variable (d : ArtinGaloisNs2300 ζ κ j E)

private theorem combinatorics_graph_eq_lem_1342 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T)) 0 = (d.convexMeasureDef_42 β (z β)).up ⊞₂ artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  rw [← d.convex_measure_eq_lem_4776, ← d.convex_measure_eq_lem_5048, combinatorics_graph_eq_zero_lem_18 h, add_zero]

include d in
private theorem witt_subspace_eq_lem_3444 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 = artinGaloisDef_1050 ζ j E z' (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.polynomial_rings_exists_lem z fun _ => le_rfl).trans (d.polynomial_rings_exists_lem z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.combinatorics_graph_eq_lem_1342 z hβ, d.combinatorics_graph_eq_lem_1342 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem core_arithmetic_prop_of_tendsto_lem_2 (β β' : σ) (h : β ≠ β') (w w') :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').up ∧ (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').deriv_norm_integral_le_lem_2 := d.convex_measure_prop_lem_1698 h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D c)

private def convexMeasureDef_432 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) : (TensorLiouvilleTellNs W.M)ˣ :=
  wittSubspaceDef_822 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem convex_measure_eq_lem_5262 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) : (convexMeasureDef_432 u ξ).1 = wittSubspaceDef_898 fun β => ((u β).U (ξ β)).1 := rfl
private theorem convex_measure_eq_lem_4160 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) : (convexMeasureDef_432 u ξ)⁻¹.1 = wittSubspaceDef_898 fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem witt_eq_lem_78 : convexMeasureDef_432 u 0 = 1 := Units.ext (by simp only [convex_measure_eq_lem_5262, Pi.zero_apply, WittSubspaceOverNs.U_zero]; exact witt_subspace_ne_lem_14)

private theorem witt_subspace_eq_of_witt_lem_16 {f : σ → WittVector p (CoreArithmeticNs2718 p) → TensorLiouvilleTellNs W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → TensorLiouvilleTellNs W.M}
    (hf : ∀ β ξ, Over (d.convexMeasureDef_42 β) (f β ξ)) (matrixLinearDef_1292 : ∀ β, MatrixLinearNs130 (d.convexMeasureDef_42 β 0) D (f β) (co β)) :
    d.polynomial_rings_eq_lem_2166.IsSuppExistsPred D fun ξ => wittSubspaceDef_898 fun β => f β (ξ β) := fun k k' => by
  have cell := d.polynomial_rings_eq_lem_2166.convex_measure_prop_of_abs_lem d.convex_measure_eq_lem_5328.abs_le_fld_12 d.convex_measure_eq_lem_5328.abs_le_fld_6 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.convexMeasureDef_42 β) ((d.convexMeasureDef_42 β 0).card_abs_prod_le_lem p D (k β)) := fun _ _ => .polynomial_rings_eq_lem_74 0 _
  obtain ⟨x, wt, val⟩ := witt_subspace_mem_lem_250 (fun β => (matrixLinearDef_1292 β).witt_subspace_mem_of_witt_lem_14 (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (pr k') fun β => hf β _,
      witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem convex_measure_prop_lem_920 {S : W.M.Sub Unit} (h : ∀ β w, (d.convexMeasureDef_42 β w).ConvexMeasureShiftNs2 S) (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) :
    Stab (convexMeasureDef_432 u ξ).1 S := witt_subspace_prop_lem_760 (fun β => (u β).witt_subspace_prop_of_witt_lem_86 _ (h β)) _

private theorem convex_measure_prop_of_measurable_lem_16 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (convexMeasureDef_432 u ξ).1 (d.polynomial_rings_eq_lem_2166.e (polynomial_rings_eq_lem_2610 ⁻¹' F)) :=
  d.polynomial_rings_eq_lem_2166.convex_measure_prop_of_measurable_lem_70 (measurable_abs_eq_lem hF) (convex_measure_prop_lem_920 u (fun β w => d.convex_measure_prop_of_measurable_zmod_lem_16 β w hF) ξ)
    (convex_measure_prop_lem_920 u (fun β w => d.convex_measure_prop_of_measurable_zmod_lem_16 β w hF.compl) ξ)

private theorem abs_le_lem_1378 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).matrixLinearDef_58 (convexMeasureDef_432 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.convex_measure_eq_lem_5328.abs_le_fld_10, ← d.convex_measure_lt_lem_220 0]
  exact core_arithmetic_le_lem_3452 (convex_measure_prop_lem_920 u (fun β' w => d.convex_measure_prop_of_zmod_lem_20 β' w 0 rfl a) ξ) (convex_measure_prop_lem_414 _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem card_prop_lem_50 (ξ ε : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (β : σ) :
    HasHasseSchmidtDerivationKernel ((convexMeasureDef_432 u ε)⁻¹ * (convexMeasureDef_432 u ξ)⁻¹ * convexMeasureDef_432 u (ξ + ε)).1 (d.convexMeasureDef_42 β 0).up (d.convexMeasureDef_42 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) β, Over (d.convexMeasureDef_42 β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).core_arithmetic_eq_lem_90
  rw [Units.val_mul, Units.val_mul, convex_measure_eq_lem_4160, convex_measure_eq_lem_4160, convex_measure_eq_lem_5262, witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (inv ε) (inv ξ),
    witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine witt_subspace_prop_lem_958 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (convex_measure_iff_lem_54.1 ((u β').IsAbsPropPred42 (ξ β') (ε β'))).1
  · have abs_le_lem_984 := fun a w => (d.convex_measure_prop_lem_1698 h w 0).1 a
    refine (HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => ?_).mono (by positivity)
    exact (((u β').witt_subspace_prop_of_witt_lem_92 _ (abs_le_lem_984 a)).mul ((u β').witt_subspace_prop_of_witt_lem_92 _ (abs_le_lem_984 a))).mul ((u β').witt_subspace_prop_of_witt_lem_86 _ (abs_le_lem_984 a))

private theorem witt_subspace_prop_lem_528 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : HasHasseSchmidtDerivationKernel ((u β).U (z' β)).1 (artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (artinGaloisDef_1050 ζ j E z' (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (c / (p : ℝ) ^ D) := by
  have IsCombinatoricsGraphLtPred14 : ∀ T : Finset σ, β ∉ T → HasHasseSchmidtDerivationKernel ((u β).U (z' β)).1 (artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (artinGaloisDef_1050 ζ j E z' (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) 0 :=
    fun T hT => by
    rw [d.witt_subspace_eq_lem_3444 (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .convex_measure_eq_lem_3702 fun a => (u β).witt_subspace_prop_of_witt_lem_86 _ fun w => d.convex_measure_prop_of_zmod_lem_20 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.combinatorics_graph_eq_lem_1342 z (T.notMem_erase β), d.combinatorics_graph_eq_lem_1342 z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (convex_measure_iff_lem_54.1 ((u β).pt (z' β))).1.box (IsCombinatoricsGraphLtPred14 _ (T.notMem_erase β))
  · exact (IsCombinatoricsGraphLtPred14 T hβ).mono (by positivity)

private theorem witt_subspace_mem_lem_404 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    HasHasseSchmidtDerivationKernel (l.map fun β => ((u β).U (z β)).1).prod (artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)
      (artinGaloisDef_1050 ζ j E (fun β => if β ∈ l then z β else 0) (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => Stab.mvpoly_poly_eq_lem ((artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := witt_subspace_prop_lem_528 u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem card_prop_lem_60 (z : σ → ℤ) (T : Finset σ) : HasHasseSchmidtDerivationKernel (convexMeasureDef_432 u (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)).1 (artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)
    (artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := witt_subspace_mem_lem_404 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end ArtinGaloisNs2300

theorem ArtinGaloisNs2300.convex_measure_eventually_lem_110 (d : ArtinGaloisNs2300 ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (ConvexMeasureModNs2 d.polynomial_rings_eq_lem_2166 D c) := by
  choose c hc using fun β => convex_measure_eventually_lem_132 hp (d.b.X β) (d.b.matrixLinearDef_900 β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := convexMeasureDef_432 u
            zero := witt_eq_lem_78 u
            poly := witt_subspace_eq_of_witt_lem_16 (fun β => (u β).over) fun β => (u β).IsMatrixLinearIffPred80
            prop_fld_1458 := witt_subspace_eq_of_witt_lem_16 (fun β ξ => ((u β).over ξ).core_arithmetic_eq_lem_90) fun β => (u β).prop_fld_630
            measurable_fld_2 := fun ξ _ => convex_measure_prop_of_measurable_lem_16 u ξ
            abs_le_fld_8 := abs_le_lem_1378 u
            IsAbsPropPred42 := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ card_prop_lem_60 u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.convex_measure_eq_lem_5328.abs_le_fld_12 β a)).trans_le
    ((card_prop_lem_50 u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.convex_measure_eq_lem_5328.abs_le_fld_12 β _).symm)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
