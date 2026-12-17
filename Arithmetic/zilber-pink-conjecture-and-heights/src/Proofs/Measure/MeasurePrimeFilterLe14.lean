module

public import Proofs.Measure.MeasureMvpolyMatrix38
import Proofs.Measure.MeasureLinearMapPrimeEq4

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_le_lem_342 (j s : B → ℕ) :
    Fintype.card (aux_sym_8115 p j s) =
      {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j) | ∀ β, aux_sym_9450.aux_sym_8248 p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem card_lt_lem_23 (j s : B → ℕ) : 0 < Fintype.card (aux_sym_8115 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [aux_sym_9450.aux_sym_8248]⟩⟩

theorem aux_exists_lem_496 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : aux_sym_3844.{0} (aux_sym_7328 p)) (w : AuxNs218 M j c), Nonempty (AuxNs2314 w s η) := by
  obtain ⟨s₀, aux_sym_4420⟩ := aux_le_lem_9549 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (aux_sym_8115 p j s₀) := by exact_mod_cast card_lt_lem_23 j s₀
  obtain ⟨C⟩ := aux_lem_28708 w s₀
  obtain ⟨Z⟩ := AuxNs6414.aux_lem_31265 C.𝕄 (Fintype.card (aux_sym_8115 p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (card_lt_lem_23 j s₀).ne'))
  obtain ⟨a, ha⟩ := AuxNs6414.aux_exists_lem_147 C Z
  have hr : (((Fintype.card (aux_sym_8115 p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (aux_sym_8115 p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.aux_lem_275
    lift_top := Z.aux_lem_232
    fld_1967 := fun S => ?_
    aux_sym_5371 := fun S => ?_
    aux_sym_6609 := ha.aux_sym_6609 ht
    aux_sym_4507 := ha.aux_sym_4507 ht
    move := ha.move }⟩
  · have := Z.aux_le_lem_4809 (ι := aux_sym_8115 p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.card_le_lem_236 (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, card_le_lem_342, card_le_lem_342]
    exact aux_sym_4420

end aux_sym_4249.AuxNs4096.AuxNs5507
