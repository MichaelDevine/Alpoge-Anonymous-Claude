import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118
import Proofs.ArtinGalois.MatrixLinearNs976Up
import Proofs.ArtinGalois.ArtinGaloisNs1164ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs1164
open Filter MvPolynomial Set IntermediateField GT UniformBounds.MatrixLinearNs976

theorem artin_galois_eq_lem_1526 : UniformBounds.IsMatrixLinearEqPred1428 := by
  intro sub _ lin_indep_exists_lem matrix_linear_exists_of_lin_indep_matrix_lem convex_measure_eq_lem_4656 k K _ _ _ _ _ fg
  by_contra H
  obtain ⟨V, v, hV⟩ := matrix_linear_exists_of_lin_indep_matrix_lem k K inferInstance fg
  obtain ⟨σ, _, ξ, top, le⟩ := complex_analytic_eq_lem_98 fg v
  obtain ⟨W, inj, IsConvexMeasureExistsPred54, CoreArithmeticNs2152⟩ : ∃ W : ℕ → IntermediateField k K, W.Injective ∧ (∀ n, GeneralType k (W n)) ∧ ∀ n, W n ≠ ⊥ := by
    have e := (Set.Infinite.diff H (finite_singleton ⊥)).natEmbedding
    exact ⟨fun n => e n, Subtype.val_injective.comp e.injective, fun n => (e n).2.1, fun n => (e n).2.2⟩
  choose a b ha hb matrix_linear_eq_lem_4104 hW using fun n => (hV (W n) (IsConvexMeasureExistsPred54 n)).elim fun E p => matrix_linear_prop_of_mvpoly_poly_lem_16 (p.1.trans le) p.2 (CoreArithmeticNs2152 n)
  obtain ⟨δ, d, T, hT, hξ⟩ := mvpoly_poly_tot_deg_iff_lem (k := k) ξ
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, prop_fld_1360, h, hk, hy, top'⟩ := ArtinGaloisStruct232 k (B := fun _ => K) fun _ => ξ
  have polynomial_rings_lt_lem_106 (n) (o : Option σ) : (o.elim 1 (a n)).totalDegree ≤ δ := by
    cases o
    exacts [totalDegree_one.trans_le δ.zero_le, (ha n _).trans d]
  have hb1 (n) := (hb n).trans d
  obtain ⟨η, hη⟩ := matrix_linear_prop_lem_2 (B := fun _ => K) (ξ := fun _ => ξ) prop_fld_1360 ρ h polynomial_rings_lt_lem_106 hb1 matrix_linear_eq_lem_4104 hy
  have f := abs_le_lem_6 (B := fun _ => K) (ξ := fun _ => ξ) (Y := fun _ => {x | ∀ A ∈ T, eval x A = 0}) l ρ h (fun _ => hξ) (T := fun _ => T) (fun _ => hT) (fun _ => rfl) polynomial_rings_lt_lem_106 hb1 matrix_linear_eq_lem_4104 none
    (fun _ => rfl) hη
  have g := artin_galois_prop_lem_1510 (B := fun _ => K) sub lin_indep_exists_lem l prop_fld_1360 ρ h hk hη f (fun i => .inr (some i)) hW IsConvexMeasureExistsPred54
  obtain ⟨j, hj, fr⟩ := artin_galois_eq_lem_6310 l prop_fld_1360 ρ h hk top hy top'
  obtain ⟨C, e⟩ := convex_measure_eq_lem_4656 k F E K j inferInstance fg fr _ g
  obtain ⟨C', e⟩ := statement_type_bridge l prop_fld_1360 ρ h j hj (w := fun n i => aeval ξ (a n i) / aeval ξ (b n)) (fun i => hη (.inr (some i))) e
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m p n q => inj ?_) e
  exact (hW m).trans ((Eq.trans p (Eq.symm q)).trans (hW n).symm)
end UniformBounds.ArtinGaloisNs1164
