import Proofs.CoreArithmetic.CoreArithmeticNs808PrimeEventuallyPred4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 Arithmetic2.AllDegreesForm CoreArithmeticNs3666

namespace CombinatoricsGraphNs548
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → towerBound → ZMod (p ^ n)}

omit [Fintype σ] in
theorem combinatorics_graph_eq_zero_lem_18 {β : σ} {T : Finset σ} (h : β ∉ T) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T) = Pi.single β 1 + polynomial_rings_prop_of_mvpoly_poly_lem_412 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, e, h]
  · simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, e]

omit [Fintype σ] in
theorem combinatorics_graph_eq_zero_lem_428 : polynomial_rings_prop_of_mvpoly_poly_lem_412 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [polynomial_rings_prop_of_mvpoly_poly_lem_412]

theorem combinatorics_graph_eq_zero_lem_238 (d : ArtinGaloisNs2300 ζ κ j E) : artinGaloisDef_1050 ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (absZmodDef_16 0 E) 0 (zmodDef_136 n j 0 0) (d.zmod_eq_lem_374 0)
  have w : zmodDef_136 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [zmodDef_136]
  simp only [zero_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h
  change ζ (absZmodDef_16 0 E) (zmodDef_136 n j 0 0) = 0
  rw [w]
  exact h

theorem combinatorics_graph_eq_lem_1342 (d : ArtinGaloisNs2300 ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 (insert β T)) 0 = (d.convexMeasureDef_42 β 0).up ⊞₂ artinGaloisDef_1050 ζ j E 0 (polynomial_rings_prop_of_mvpoly_poly_lem_412 T) 0 := by
  have single := d.convex_measure_eq_lem_4776 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.convex_measure_eq_lem_5048, combinatorics_graph_eq_zero_lem_18 h, add_zero]

theorem combinatorics_graph_eq_lem_4520 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (φ : TensorLiouvilleTellNs M) : HasHasseSchmidtDerivationKernel φ 0 0 0 := fun a => by
  rw [sub_zero, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs
  · exact le_top
  · exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 φ).le

theorem combinatorics_graph_eq_lem_6240 (d : ArtinGaloisNs2300 ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, WittSubspaceOverNs (d.convexMeasureDef_42 β) D c)
    (ξ : WittSubspaceNs1048.ArtinGaloisNs1088 p σ (CoreArithmeticNs2718 p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : HasHasseSchmidtDerivationKernel ((u β).U (ξ β)).1 (d.convexMeasureDef_42 β 0).up y ε) :
    HasHasseSchmidtDerivationKernel (wittSubspaceDef_898 fun β => ((u β).U (ξ β)).1) (d.convexMeasureDef_42 β 0).up y ε := by
  set f : σ → TensorLiouvilleTellNs W.M := fun β => ((u β).U (ξ β)).1
  have polynomialRingsDef_124 : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).witt_subspace_prop_lem_6 (d.convex_measure_prop_lem_1698 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : wittSubspaceDef_898 f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [wittSubspaceDef_898, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => polynomialRingsDef_124 a b))
  have artin_galois_exists_of_submodule_lem : ∀ a, MatrixLinearNs370.Stab ((Finset.univ.toList.erase β).map f).prod ((d.convexMeasureDef_42 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => MatrixLinearNs370.Stab φ _) (fun _ _ h h' => h.mul h') (MatrixLinearNs370.Stab.mvpoly_poly_eq_lem _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').witt_subspace_prop_of_witt_lem_86 (ξ β') fun z => (d.convex_measure_prop_lem_1698 ne z 0).1 a
  rw [split]
  simpa using h.mul (HasHasseSchmidtDerivationKernel.convex_measure_eq_lem_3702 artin_galois_exists_of_submodule_lem)

end CombinatoricsGraphNs548

open CombinatoricsGraphNs548 in
theorem card_abs_eq_lem : CombinatoricsGraphNs548 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε h_step_hyp_10354 h_step_hyp_33810 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [combinatorics_graph_eq_zero_lem_428, combinatorics_graph_eq_zero_lem_238 d, h_step_hyp_10354, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact combinatorics_graph_eq_lem_4520 _
  | insert β T hβ ih =>
    rw [combinatorics_graph_eq_lem_1342 d hβ, h_step_hyp_33810 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((combinatorics_graph_eq_lem_6240 d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs808
