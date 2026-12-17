module

public import Proofs.Measure.MeasureMvpolyMatrix11
import Proofs.Measure.MeasureLinearMapPrimeEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem card_le_lem_342 (j s : B → ℕ) :
    Fintype.card (aux_sym_8115 p j s) = {I : aux_sym_9450.aux_sym_87 (auxDef_1572 j) | ∀ β, aux_sym_9450.aux_sym_8248 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem card_lt_lem_23 (j s : B → ℕ) : 0 < Fintype.card (aux_sym_8115 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [aux_sym_9450.aux_sym_8248]⟩⟩

theorem aux_exists_lem_496 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : aux_sym_3844.{0} (aux_sym_7328 p)) (w : AuxNs218 M j c), Nonempty (AuxNs2314 w s η) := by
  obtain ⟨s, aux_sym_4420⟩ := aux_le_lem_9549 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← card_le_lem_342 j s, ← card_le_lem_342 j fun β => s β + c * p ^ j β] at aux_sym_4420
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (aux_sym_8115 p j s) := Nat.cast_pos.2 (card_lt_lem_23 j s)
  obtain ⟨C⟩ := aux_lem_28708 w s
  obtain ⟨Z⟩ : Nonempty (AuxNs6414.AuxNs1544 C.𝕄 (Fintype.card (aux_sym_8115 p j s) : ℝ)⁻¹) :=
    AuxNs6414.aux_lem_31265 C.𝕄 (Fintype.card (aux_sym_8115 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (card_lt_lem_23 j s).ne'))
  obtain ⟨a, ha⟩ := AuxNs6414.aux_exists_lem_147 C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.aux_lem_275, lift_top := Z.aux_lem_232
            fld_1967 S := ?_, aux_sym_5371 S := ?_, aux_sym_6609 := ha.aux_sym_6609 bound, aux_sym_4507 := ha.aux_sym_4507 bound, move := ha.move }⟩
  ·
    let incl : aux_sym_8115 p j s → aux_sym_8115 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.aux_le_lem_4809 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ aux_sym_6360 S := ENNReal.toReal_nonneg
    refine (Z.card_le_lem_236 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 aux_sym_4420) nonneg

end aux_sym_4249.AuxNs4096.AuxNs5507
