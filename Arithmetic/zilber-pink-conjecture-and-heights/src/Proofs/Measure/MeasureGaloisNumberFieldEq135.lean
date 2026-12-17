module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureZmodDistLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem aux_eq_lem_7382 (x : aux_sym_8728 w.D q) (j : w.D) : (w.aux_decl_33 β).repr (aux_sym_1850 (w.aux_decl_33 β) x) j = ((x j).val : ℤ) := by
  rw [aux_sym_1850, Module.Basis.repr_sum_self]

theorem aux_lem_14091 {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : Loc X) : Loc (w.algHomDef_175 β X) :=
  hX.comp (aux_sym_1850 (w.aux_decl_33 β))

theorem card_eq_lem_11 [NeZero q] : Fintype.card (aux_sym_8728 w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem aux_injective_lem_133 [NeZero q] : Function.Injective (fun x : aux_sym_8728 w.D q => aux_sym_1850 (w.aux_decl_33 β) x) := by
  intro x y hxy
  funext j
  have h := w.aux_eq_lem_7382 β x j
  rw [show aux_sym_1850 (w.aux_decl_33 β) x = aux_sym_1850 (w.aux_decl_33 β) y from hxy, w.aux_eq_lem_7382 β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem number_field_card_le_lem [NeZero q] (x : aux_sym_8728 w.D q) :
    NumberField.house ((aux_sym_1850 (w.aux_decl_33 β) x : 𝓞 L) : L) ≤ w.aux_sym_9065 * Fintype.card w.D * q := by
  have hc : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have hj : ∀ j, (|(w.aux_decl_33 β).repr (aux_sym_1850 (w.aux_decl_33 β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.aux_eq_lem_7382 β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((aux_sym_1850 (w.aux_decl_33 β) x : 𝓞 L) : L)
      ≤ w.aux_sym_9065 * ∑ j, (|(w.aux_decl_33 β).repr (aux_sym_1850 (w.aux_decl_33 β) x) j| : ℝ) := (w.fld_2853.house β _).2
    _ ≤ w.aux_sym_9065 * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.aux_sym_9065 * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem aux_le_lem_1090 [NeZero q] (x : aux_sym_8728 w.D q) : finsetDef_86 (w.aux_decl_33 β) (aux_sym_1850 (w.aux_decl_33 β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.aux_eq_lem_7382 β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
