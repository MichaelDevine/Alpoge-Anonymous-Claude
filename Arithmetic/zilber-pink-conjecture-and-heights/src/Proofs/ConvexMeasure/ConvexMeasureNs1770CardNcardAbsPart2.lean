module

public import Proofs.MatrixLinear.ConvexMeasureNs1770ProofMatrixLinearNs2108Part2
import Proofs.ConvexMeasure.MatrixLinearConstructionWittSubspaceMemPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_ncard_abs_le_lem_12 (j s : B → ℕ) :
    Fintype.card (MatrixLinearNs2108 p j s) =
      {I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) | ∀ β, WittSubspaceNs1048.absDef_436 p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem card_exists_lem_100 (j s : B → ℕ) : 0 < Fintype.card (MatrixLinearNs2108 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittSubspaceNs1048.absDef_436]⟩⟩

theorem convex_measure_nonempty_lem_16 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)) (w : CoreArithmeticNs106 M j c), Nonempty (ConvexMeasureModNs w s η) := by
  obtain ⟨s₀, witt_subspace_prop_of_exp_tot_deg_lem⟩ := ncard_abs_le_lem_56 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (MatrixLinearNs2108 p j s₀) := by exact_mod_cast card_exists_lem_100 j s₀
  obtain ⟨C⟩ := convex_measure_eq_lem_6604 w s₀
  obtain ⟨Z⟩ := MatrixLinearConstructionNs.matrix_linear_eq_lem_13172 C.𝕄 (Fintype.card (MatrixLinearNs2108 p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (card_exists_lem_100 j s₀).ne'))
  obtain ⟨a, ha⟩ := MatrixLinearConstructionNs.polynomial_rings_eq_lem_1816 C Z
  have hr : (((Fintype.card (MatrixLinearNs2108 p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (MatrixLinearNs2108 p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.submodule_eq_lem_6
    lift_top := Z.matrix_linear_eq_lem_76
    prop_fld_1546 := fun S => ?_
    log_le_lem_776 := fun S => ?_
    abs_le_lem_1434 := ha.abs_le_lem_1434 ht
    abs_exists_lem_216 := ha.abs_exists_lem_216 ht
    move := ha.move }⟩
  · have := Z.card_le_of_inj_lem_6 (ι := MatrixLinearNs2108 p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.inj_card_eq_zero_lem_2 (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, card_ncard_abs_le_lem_12, card_ncard_abs_le_lem_12]
    exact witt_subspace_prop_of_exp_tot_deg_lem

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
