module

public import Proofs.ConvexMeasure.ConvexMeasureNs316ArtinGaloisPred116
public import Proofs.CombinatoricsGraph.MatrixLinearNs760Prod8
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2108ClosureZmodEq762

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs316

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.MatrixLinearNs760 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs198

theorem zmod_eq_of_prime_lem_24 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    IsArtinGaloisPropPred116 p 1 X (fun _ => 1) (some 0) ∧ natDegDef_16 (1 : (ZMod p)[X]) X = 1 := by
  have hl : natDegDef_16 (1 : (ZMod p)[X]) X = 1 := ArtinGaloisNs2108.combinatorics_graph_eq_lem_776
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := ArtinGaloisNs2108.combinatorics_graph_prop_of_zmod_lem_46 (1 : (ZMod p)[X]) X _ (ArtinGaloisNs2108.poly_coeff_abs_eq_lem_2 _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, ArtinGaloisNs2108.poly_prime_inj_eq_lem]
  · rw [ArtinGaloisNs2108.combinatorics_graph_prop_of_zmod_lem_48, ArtinGaloisNs2108.poly_coeff_abs_eq_lem_2]

theorem sum_zmod_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (h_step_hyp_18170 : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : Node2), IsArtinGaloisPropPred116 p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * natDegDef_16 f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have h_step_hyp_25618 : ∑ x ∈ zmodDef_308 p, e (zmodDef_330 p x) = 2 * d + 1 := by
    rw [ArtinGaloisNs2108.sum_mem_lem_2020 (p := p) (fun v => e v)]; exact hsum
  have h_ne_hyp_446 : ∀ x ∈ zmodDef_308 p, ∀ y ∈ zmodDef_308 p, x ≠ y → d < e (zmodDef_330 p x) + e (zmodDef_330 p y) := by
    intro x hx y hy hxy
    refine h_step_hyp_18170 _ _ fun h => hxy ?_
    rw [← ArtinGaloisNs2108.convex_measure_eq_of_zmod_lem_8 hx, ← ArtinGaloisNs2108.convex_measure_eq_of_zmod_lem_8 hy, h]
  obtain ⟨f, g, hcop, h_nat_deg_hyp_56, h_step_hyp_52460, c, hc, hN⟩ :=
    ArtinDedekindLSeries.MatrixLinearNs760.coprime_eq_lem (zmodDef_308 p) (ArtinGaloisNs2108.card_zmod_mem_lem_8 (p := p)) (fun x => e (zmodDef_330 p x)) d h_step_hyp_25618 h_ne_hyp_446
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := ArtinGaloisNs2108.matrix_linear_eq_of_zmod_lem_102 (p := p) (coeffDef_78 f g (Node2.IsSubmoduleIffPred p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, h_nat_deg_hyp_56, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩, fun v => by rw [matrix_linear_eq_zero_lem_1192]; exact Nat.sub_le _ _, ?_⟩
  · rw [matrix_linear_eq_zero_lem_1192] at core_arithmetic_eq_lem_15176 ⊢
    have hlt : c (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) < e (zmodDef_330 p (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v))) := by
      rw [ArtinGaloisNs2108.convex_measure_eq_lem_914 (p := p)]; omega
    obtain ⟨zmodDef_48, h_step_hyp_30152⟩ := (hN _ (ArtinGaloisNs2108.zmod_exists_lem_70 v)).2 hlt
    obtain ⟨h1, h2⟩ := ArtinGaloisNs2108.combinatorics_graph_prop_of_zmod_lem_46 f g _ zmodDef_48
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [ArtinGaloisNs2108.convex_measure_eq_lem_914 (p := p)] at h_step_hyp_30152
    exact h_step_hyp_30152
  · rw [ht, ArtinGaloisNs2108.combinatorics_graph_prop_of_zmod_lem_48]
  · have h_le_hyp_2026 : ∑ x ∈ zmodDef_308 p, c x = ∑ v, c (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) := by
      rw [← ArtinGaloisNs2108.sum_mem_lem_2020 (p := p) (fun v => c (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [ArtinGaloisNs2108.convex_measure_eq_of_zmod_lem_8 hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (Node2.IsSubmoduleIffPred p (polynomial_rings_dvd_of_mvpoly_poly_lem v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [matrix_linear_eq_zero_lem_1192]; omega
    rw [h_le_hyp_2026] at hc
    omega

end ArtinDedekindLSeries.Filter.ConvexMeasureNs316
