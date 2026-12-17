import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249

namespace AuxNs5250

theorem aux_eq_lem_5373 {T : aux_sym_223} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.aux_eq_lem_15046 X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.aux_eq_lem_15046 Y W,
    sup_comm X W, T.aux_eq_lem_8750 (le_sup_right : W ≤ Y ⊔ W) X]

end AuxNs5250

theorem aux_lem_6927 : AuxNs5250 := by
  intro A ℓ a U U' ha
  have hY : A.B.aux_sym_2528 ℓ (U ⊓ U') ≤ A.B.aux_sym_2528 ℓ U := (A.B.aux_sym_2528 ℓ).mono inf_le_left
  have hY' : A.B.aux_sym_2528 ℓ (U ⊓ U') ≤ A.B.aux_sym_2528 ℓ U' := (A.B.aux_sym_2528 ℓ).mono inf_le_right
  have split := AuxNs5250.aux_eq_lem_5373 hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o)
  rw [A.B.fld_1415 ℓ a U ha, A.B.fld_1415 ℓ a _ ha] at split
  have finite : (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U)
      (A.B.aux_sym_2528 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (aux_sym_3844.aux_le_lem_9167 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (aux_sym_3844.aux_le_lem_9167 _))] at real
  calc A.B.auxDef_13309 ℓ a U U'
      ≤ ((A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ U)
          (A.B.aux_sym_2528 ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.aux_sym_68 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.aux_sym_68 ℓ).T.aux_le_lem_9646 _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * AuxStruct315.rel U U' := by
        rw [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, mul_sub]
        linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
