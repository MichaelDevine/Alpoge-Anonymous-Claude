module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ProofMatrixLinearNs2108
import Proofs.ConvexMeasure.MatrixLinearConstructionWittSubspaceMem

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_ncard_abs_le_lem_12 (j s : B → ℕ) :
    Fintype.card (MatrixLinearNs2108 p j s) = {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) | ∀ β, WittSubspaceNs1048.absDef_436 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_exists_lem_100 (j s : B → ℕ) : 0 < Fintype.card (MatrixLinearNs2108 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittSubspaceNs1048.absDef_436]⟩⟩

theorem convex_measure_nonempty_lem_16 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (w : CoreArithmeticNs106 M j c), Nonempty (ConvexMeasureModNs w s η) := by
  obtain ⟨s, witt_subspace_prop_of_exp_tot_deg_lem⟩ := ncard_abs_le_lem_56 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_ncard_abs_le_lem_12 j s, ← card_ncard_abs_le_lem_12 j fun β => s β + c * p ^ j β] at witt_subspace_prop_of_exp_tot_deg_lem
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (MatrixLinearNs2108 p j s) := Nat.cast_pos.2 (card_exists_lem_100 j s)
  obtain ⟨C⟩ := convex_measure_eq_lem_6604 w s
  obtain ⟨Z⟩ : Nonempty (MatrixLinearConstructionNs.MatrixLinearNs598 C.𝕄 (Fintype.card (MatrixLinearNs2108 p j s) : ℝ)⁻¹) :=
    MatrixLinearConstructionNs.matrix_linear_eq_lem_13172 C.𝕄 (Fintype.card (MatrixLinearNs2108 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_exists_lem_100 j s).ne'))
  obtain ⟨a, ha⟩ := MatrixLinearConstructionNs.polynomial_rings_eq_lem_1816 C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.submodule_eq_lem_6, lift_top := Z.matrix_linear_eq_lem_76
            prop_fld_1546 S := ?_, log_le_lem_776 S := ?_, abs_le_lem_1434 := ha.abs_le_lem_1434 bound, abs_exists_lem_216 := ha.abs_exists_lem_216 bound, move := ha.move }⟩
  ·
    let incl : MatrixLinearNs2108 p j s → MatrixLinearNs2108 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.card_le_of_inj_lem_6 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ matrixLinearDef_900 S := ENNReal.toReal_nonneg
    refine (Z.inj_card_eq_zero_lem_2 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 witt_subspace_prop_of_exp_tot_deg_lem) nonneg

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
