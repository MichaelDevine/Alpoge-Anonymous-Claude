module

public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.CombinatoricsGraph.MatrixLinearNs760Prod8
public import Proofs.CoreArithmetic.MatrixLinearNs760ZmodZmod90
import Proofs.CoreArithmetic.PolynomialRingsNs1494CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.MatrixLinearNs760

variable {p : ℕ} [Fact p.Prime]

theorem combinatorics_graph_prop_of_zmod_lem_48 (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (coeffDef_78 f g v) ∧
      IsZmodExistsPred14 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = valPrimeSpectrumDef_6 v (natDegDef_16 f g) (convexMeasureDef_430 (coeffDef_78 f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), linear_recurrence_le_lem (K := AlgClosureLoc6 p) p u = u.map (algebraMap (ZMod p) (AlgClosureLoc6 p)) := fun _ => rfl
  have h1 : zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (coeffDef_78 f g v) := by
    rw [hr, hr]
    show coeffDef_78 (f.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) (g.map (algebraMap (ZMod p) (AlgClosureLoc6 p)))
        (v.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) = (coeffDef_78 f g v).map (algebraMap (ZMod p) (AlgClosureLoc6 p))
    exact PolynomialRingsNs1494.core_arithmetic_eq_lem_14900 (algebraMap (ZMod p) (AlgClosureLoc6 p)) f g v
  refine ⟨h1, ?_⟩
  unfold IsZmodExistsPred14
  rw [h1, hr, hr]
  show valPrimeSpectrumDef_6 (v.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) (natDegDef_16 f g) (convexMeasureDef_430 ((coeffDef_78 f g v).map (algebraMap (ZMod p) (AlgClosureLoc6 p)))
      (f.map (algebraMap (ZMod p) (AlgClosureLoc6 p))) (g.map (algebraMap (ZMod p) (AlgClosureLoc6 p)))) = _
  rw [PolynomialRingsNs1494.core_arithmetic_lt_lem_136, PolynomialRingsNs1494.core_arithmetic_eq_lem_4582]

theorem sum_zmod_ne_zero_of_coprime_card_lem (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ natDegDef_16 f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + natDegDef_16 f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v ∧ e - c v ≤ IsZmodExistsPred14 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)) ∧
      ∀ s : Node2, ∃ t : Node2, linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (t.IsSubmoduleIffPred p) = zmodZmodDef_8 f g (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have h_step_hyp_18170 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, core_arithmetic_eq_lem_15176⟩ := ArtinDedekindLSeries.MatrixLinearNs760.coprime_eq_lem N hN (fun _ => 2 * k + 1) _ hsum h_step_hyp_18170
  have h_mem_hyp_1784 : ∀ x : OnePoint (ZMod p), ∃ t : Node2, t.IsSubmoduleIffPred p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [Node2.IsSubmoduleIffPred, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v h_card_hyp_180 coeff_ne_zero_of_val_lem
    obtain ⟨-, matrix_linear_eq_lem_4296⟩ := core_arithmetic_eq_lem_15176 v h_card_hyp_180
    obtain ⟨hfix, h_step_hyp_30152⟩ := matrix_linear_eq_lem_4296 (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, norm_le_lem_480⟩ := combinatorics_graph_prop_of_zmod_lem_48 f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [norm_le_lem_480, hfix]
    exact h_step_hyp_30152
  · intro s
    obtain ⟨t, ht⟩ := h_mem_hyp_1784 (coeffDef_78 f g (s.IsSubmoduleIffPred p))
    refine ⟨t, ?_⟩
    rw [ht, (combinatorics_graph_prop_of_zmod_lem_48 f g (s.IsSubmoduleIffPred p)).1]

end ArtinDedekindLSeries.ConvexMeasureNs1488
