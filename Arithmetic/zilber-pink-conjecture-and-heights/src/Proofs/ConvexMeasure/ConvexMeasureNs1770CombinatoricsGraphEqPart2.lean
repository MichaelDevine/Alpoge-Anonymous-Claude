module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1770ModMeasurableEq146
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart4
import Proofs.WittSubspace.ConvexMeasureNs1770AlgebraMatrixLinearNs2040Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1770MeasurableEq76Part2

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
private theorem combinatorics_graph_eq_zero_lem_18 {β : σ} {T : Finset σ} (h : β ∉ T) :
    polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T) = Pi.single β 1 + polynomial_rings_prop_of_mvpoly_poly_lem_412 T := by
  funext x
  by_cases e : x = β <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, e, h]
namespace ArtinGaloisNs2300
variable (d : ArtinGaloisNs2300 ζ κ j E)

private theorem combinatorics_graph_eq_lem_1342 (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T)) 0 = (d.convexMeasureDef_42 β (z β)).up ⊞₂ artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  rw [combinatorics_graph_eq_zero_lem_18 h, ← d.convex_measure_eq_lem_4776 z β, ← d.convex_measure_eq_lem_5048, add_zero]
include d in
private theorem witt_subspace_eq_lem_3444 {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 = artinGaloisDef_1050 ζ j E z' (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [d.polynomial_rings_exists_lem z, d.polynomial_rings_exists_lem z'] <;> intro <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]
  | @insert β T hβ ih =>
    rw [d.combinatorics_graph_eq_lem_1342 z hβ, d.combinatorics_graph_eq_lem_1342 z' hβ, h β (Finset.mem_insert_self β T),
      ih fun γ hγ => h γ (Finset.mem_insert_of_mem hγ)]
private theorem core_arithmetic_prop_of_tendsto_lem_2 (β β' : σ) (h : β ≠ β') (w w') :
    (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').up ∧ (d.convexMeasureDef_42 β w).WittSubspacePointsNs4 (d.convexMeasureDef_42 β' w').deriv_norm_integral_le_lem_2 :=
  d.convex_measure_prop_lem_1698 h w w'
variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D c)

private def convexMeasureDef_432 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) : (TensorLiouvilleTellNs W.M)ˣ :=
  wittSubspaceDef_822 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem convex_measure_eq_lem_5262 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) :
    (convexMeasureDef_432 u ξ).1 = wittSubspaceDef_898 fun β => ((u β).U (ξ β)).1 := rfl
private theorem convex_measure_eq_lem_4160 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) :
    (convexMeasureDef_432 u ξ)⁻¹.1 = wittSubspaceDef_898 fun β => ((u β).U (ξ β))⁻¹.1 := rfl
private theorem witt_eq_lem_78 : convexMeasureDef_432 u 0 = 1 :=
  Units.ext (by simp [convex_measure_eq_lem_5262, WittSubspaceOverNs.U_zero, witt_subspace_ne_lem_14])
private theorem witt_subspace_eq_of_witt_lem_16 {f : σ → WittVector p (CoreArithmeticNs2718 p) → TensorLiouvilleTellNs W.M}
    {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → TensorLiouvilleTellNs W.M}
    (hf : ∀ β ξ, Over (d.convexMeasureDef_42 β) (f β ξ)) (matrixLinearDef_1292 : ∀ β, MatrixLinearNs130 (d.convexMeasureDef_42 β 0) D (f β) (co β)) :
    d.polynomial_rings_eq_lem_2166.IsSuppExistsPred D fun ξ => wittSubspaceDef_898 fun β => f β (ξ β) := by
  intro k k'
  obtain ⟨co, hw, hF⟩ := witt_subspace_mem_lem_250
    (fun β => (matrixLinearDef_1292 β).witt_subspace_mem_of_witt_lem_14 (k' β) (k β)) Finset.univ.toList
  refine ⟨co, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [hw I hI β, Finset.sum_map_toList]
    simp [Finset.univ_sum_single]
  have matrix_linear_eventually_lem_124 : ∀ β (i : ℤ), Over (d.convexMeasureDef_42 β) ((d.convexMeasureDef_42 β 0).card_abs_prod_le_lem p D i) := fun _ _ => Over.polynomial_rings_eq_lem_74 0 _
  have el := d.polynomial_rings_eq_lem_2166.convex_measure_prop_of_abs_lem d.convex_measure_eq_lem_5328.abs_le_fld_12 d.convex_measure_eq_lem_5328.abs_le_fld_6 D
  rw [el, el,
    witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => matrix_linear_eventually_lem_124 β (k' β)) (fun β => hf β (ξ β)),
    witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (matrix_linear_eventually_lem_124 β (k' β)).mul (hf β (ξ β))) (fun β => matrix_linear_eventually_lem_124 β (k β))]
  exact hF ξ
private theorem convex_measure_prop_lem_920 {S : W.M.Sub Unit} (h : ∀ β w, (d.convexMeasureDef_42 β w).ConvexMeasureShiftNs2 S)
    (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) : Stab (convexMeasureDef_432 u ξ).1 S :=
  witt_subspace_prop_lem_760 (fun β => (u β).witt_subspace_prop_of_witt_lem_86 (ξ β) (h β)) _
private theorem convex_measure_prop_of_measurable_lem_16 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) {F : Set (σ → ℝ)}
    (hF : MeasurableSet F) : Commute (convexMeasureDef_432 u ξ).1 (d.polynomial_rings_eq_lem_2166.e (polynomial_rings_eq_lem_2610 ⁻¹' F)) :=
  d.polynomial_rings_eq_lem_2166.convex_measure_prop_of_measurable_lem_70 (measurable_abs_eq_lem hF) (convex_measure_prop_lem_920 u (fun β w => d.convex_measure_prop_of_measurable_zmod_lem_16 β w hF) ξ)
    (convex_measure_prop_lem_920 u (fun β w => d.convex_measure_prop_of_measurable_zmod_lem_16 β w hF.compl) ξ)
private theorem abs_le_lem_1378 (ξ : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).matrixLinearDef_58 (convexMeasureDef_432 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  have k : ∀ β' w, (d.convexMeasureDef_42 β' w).WittSubspacePointsNs4 (d.convexMeasureDef_36 β).up := fun β' w =>
    d.convex_measure_lt_lem_220 0 β ▸ d.convex_measure_prop_of_zmod_lem_20 β' w 0 (s := 0) rfl
  rw [d.convex_measure_eq_lem_5328.abs_le_fld_10]
  exact congrArg (·.step a) (convex_measure_eq_lem_7458 (u := convexMeasureDef_432 u ξ) (x := (d.convexMeasureDef_36 β).up) fun a' =>
    convex_measure_prop_lem_920 u (fun β' w => k β' w a') ξ)
variable (hc : 0 ≤ c)
include hc

private theorem card_prop_lem_50 (ξ ε : MatrixLinearNs1650.WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (β : σ) :
    HasHasseSchmidtDerivationKernel ((convexMeasureDef_432 u ε)⁻¹ * (convexMeasureDef_432 u ξ)⁻¹ * convexMeasureDef_432 u (ξ + ε)).1 (d.convexMeasureDef_42 β 0).up (d.convexMeasureDef_42 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have matrix_linear_eventually_lem_124 := fun β ξ => (u β).over ξ
  rw [Units.val_mul, Units.val_mul, convex_measure_eq_lem_4160, convex_measure_eq_lem_4160, convex_measure_eq_lem_5262,
    witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => (matrix_linear_eventually_lem_124 β _).core_arithmetic_eq_lem_90) (fun β => (matrix_linear_eventually_lem_124 β _).core_arithmetic_eq_lem_90),
    witt_subspace_eq_lem_100 d.core_arithmetic_prop_of_tendsto_lem_2 (fun β => ((matrix_linear_eventually_lem_124 β _).core_arithmetic_eq_lem_90).mul (matrix_linear_eventually_lem_124 β _).core_arithmetic_eq_lem_90) (fun β => matrix_linear_eventually_lem_124 β _)]
  refine (witt_subspace_prop_lem_958 (c := c / (p : ℝ) ^ D) (fun β' => ?_) Finset.univ.toList).mono (by simp)
  by_cases hb : β' = β
  · subst hb
    exact (convex_measure_iff_lem_54.1 ((u β').IsAbsPropPred42 (ξ β') (ε β'))).1
  refine (HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => ?_).mono (div_nonneg hc (by positivity))
  have s := ((u β').artin_galois_exists_of_submodule_lem _ fun z => (d.core_arithmetic_prop_of_tendsto_lem_2 β' β hb z 0).1 a).1
  exact ((s _).2.mul (s _).2).mul (s _).1
private theorem witt_subspace_prop_lem_528 {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0)
    (off : ∀ β', β' ≠ β → z' β' = z β') (T : Finset σ) :
    HasHasseSchmidtDerivationKernel ((u β).U (z' β)).1 (artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (artinGaloisDef_1050 ζ j E z' (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)
      (c / (p : ℝ) ^ D) := by
  have fix := fun T (hT : β ∉ T) => HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a =>
    (u β).witt_subspace_prop_of_witt_lem_86 (z' β) fun w => d.convex_measure_prop_of_zmod_lem_20 β w z (s := polynomial_rings_prop_of_mvpoly_poly_lem_412 T) (t := 0) (if_neg hT) a
  by_cases hT : β ∈ T
  · rw [← Finset.insert_erase hT, d.combinatorics_graph_eq_lem_1342 z (Finset.notMem_erase β T),
      d.combinatorics_graph_eq_lem_1342 z' (Finset.notMem_erase β T),
      witt_subspace_eq_lem_3444 d (T := T.erase β) fun γ hγ => off γ (Finset.ne_of_mem_erase hγ), h₀, Int.cast_zero]
    exact ((convex_measure_iff_lem_54.1 ((u β).pt (z' β))).1.box (fix _ (Finset.notMem_erase β T))).mono
      (add_zero _).le
  rw [← witt_subspace_eq_lem_3444 d fun γ hγ => (off γ fun e => hT (e ▸ hγ)).symm]
  exact (fix T hT).mono (div_nonneg hc (by positivity))
private theorem witt_subspace_mem_lem_404 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    HasHasseSchmidtDerivationKernel (l.map fun β => ((u β).U (z β)).1).prod (artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)
      (artinGaloisDef_1050 ζ j E (fun β => if β ∈ l then z β else 0) (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil =>
    rw [show (fun β : σ => if β ∈ ([] : List σ) then z β else 0) = 0 by funext; simp]
    simpa using HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 fun a => Stab.mvpoly_poly_eq_lem ((artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have := (witt_subspace_prop_lem_528 u hc (z := fun γ => if γ ∈ l then z γ else 0)
      (z' := fun γ => if γ ∈ β :: l then z γ else 0) (if_neg hβ)
      (fun γ hγ => by simp [hγ]) T).mul (ih hl)
    simpa [add_one_mul, add_comm] using this
private theorem card_prop_lem_60 (z : σ → ℤ) (T : Finset σ) :
    HasHasseSchmidtDerivationKernel (convexMeasureDef_432 u (MatrixLinearNs1650.WittSubspaceNs1048.wittDef_82 p (CoreArithmeticNs2718 p) z)).1 (artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0)
      (artinGaloisDef_1050 ζ j E z (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have := witt_subspace_mem_lem_404 u hc z T (Finset.nodup_toList Finset.univ)
  simp at this
  exact this
end ArtinGaloisNs2300

theorem ArtinGaloisNs2300.convex_measure_eventually_lem_110 (d : ArtinGaloisNs2300 ζ κ j E) (hp : p ≠ 2) :
    ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (ConvexMeasureModNs2 d.polynomial_rings_eq_lem_2166 D c) := by
  choose c hc using fun β => convex_measure_eventually_lem_132 hp (d.b.X β) (d.b.matrixLinearDef_900 β)
  obtain ⟨C, hC⟩ := Finite.exists_le fun β => ⌈c β⌉₊
  refine ⟨Fintype.card σ * C, ?_⟩
  filter_upwards [Filter.eventually_all.2 hc] with D hD
  let u β : WittSubspaceOverNs (d.convexMeasureDef_42 β) D C := (hD β).some.mono ((Nat.le_ceil _).trans (Nat.cast_le.2 (hC β)))
  exact ⟨{
    U := ArtinGaloisNs2300.convexMeasureDef_432 u
    zero := ArtinGaloisNs2300.witt_eq_lem_78 u
    poly := ArtinGaloisNs2300.witt_subspace_eq_of_witt_lem_16 (fun β => (u β).over)
      fun β => (u β).IsMatrixLinearIffPred80
    prop_fld_1458 := ArtinGaloisNs2300.witt_subspace_eq_of_witt_lem_16 (fun β ξ => ((u β).over ξ).core_arithmetic_eq_lem_90) fun β => (u β).prop_fld_630
    measurable_fld_2 := fun ξ _ hF => ArtinGaloisNs2300.convex_measure_prop_of_measurable_lem_16 u ξ hF
    abs_le_fld_8 := ArtinGaloisNs2300.abs_le_lem_1378 u
    IsAbsPropPred42 := fun ξ ε β a => by
      rw [show d.polynomial_rings_eq_lem_2166.C = d.C from rfl, d.convex_measure_eq_lem_5328.abs_le_fld_12, d.convex_measure_eq_lem_5328.abs_le_fld_12]
      exact (ArtinGaloisNs2300.card_prop_lem_50 u C.cast_nonneg ξ ε β).mono (by rw [Nat.cast_mul, mul_div_assoc]) a
    pt := fun z T a => (ArtinGaloisNs2300.card_prop_lem_60 u C.cast_nonneg z T).mono
      (by rw [Nat.cast_mul, mul_div_assoc]) a }⟩
end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
