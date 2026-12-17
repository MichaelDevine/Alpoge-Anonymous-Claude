import Proofs.NumberField.NumberFieldFinrankNorm2

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4507
variable {T : aux_sym_223}

theorem aux_le_lem_4895 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.aux_le_lem_7259 X (X ⊓ Y') _).trans ?_
  rw [T.fld_2898, add_comm]
  exact add_le_add (T.aux_le_lem_8682 X Y Y') le_rfl

theorem aux_le_lem_1238 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (aux_sym_4634 : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.aux_eq_lem_11512 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.aux_eq_lem_15046, T.aux_eq_lem_15046, ← sup_sup_distrib_right, T.aux_eq_lem_15046,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.aux_eq_lem_15046, ← aux_sym_4634, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.aux_le_lem_5168 le W)
  have aux_sym_9805 := T.aux_le_lem_7259 B (S ⊔ S') W
  rw [key, add_comm] at aux_sym_9805
  exact (ENNReal.add_le_add_iff_right fin).1 aux_sym_9805

end AuxNs4507

open AuxNs4507 in
theorem aux_lem_18755 (hb : auxDef_13837) (h : AuxNs3717) : AuxNs4507 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.fld_1415 ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * aux_sym_3844.aux_sym_6360 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (aux_sym_3844.aux_le_lem_9167 S)
  have aux_sym_4634 : (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U ⊓ A.B.aux_sym_2528 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, aux_sym_3844.aux_eq_lem_14465]
  have h_step_39159 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.aux_sym_2528 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.aux_le_lem_9646 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.aux_le_lem_7259 (A.B.aux_sym_2528 ℓ V)
      ((A.B.aux_sym_2528 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.aux_sym_2528 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (aux_le_lem_4895 _ _ _) (aux_le_lem_1238 ((A.B.aux_sym_2528 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) aux_sym_4634)))
  rw [← hb A ℓ U U'] at bound
  unfold AuxNs4244.auxDef_13309 AuxNs4244.auxDef_9267
  rw [← ENNReal.toReal_add (h_step_39159 _ _) (h_step_39159 _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_step_39159 _ _, h_step_39159 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h_step_39159 _ _, h_step_39159 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxStruct328
