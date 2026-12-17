import Proofs.Computability.Computable121
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly73
import Proofs.General.AuxLemmas992

namespace aux_sym_5167.CurveBoundsInternal
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 AuxNs3019 AuxNs3019.AuxNs6255 AuxNs3019.aux_sym_2892 Polynomial

def strongBoundInternal (g : ℕ) : ℕ := ack 18 (g + 5)

def auxDef_8252 : ℕ → ℕ := aux_sym_1727^[16] fun b => ack (4 * b + 21) (b + 5)

theorem aux_eq_lem_16548 : strongBoundInternal = fun g => ack 18 (g + 5) := Eq.refl strongBoundInternal

theorem aux_eq_lem_11087 : auxDef_8252 = aux_sym_1727^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl auxDef_8252

theorem computable_lem_250 : Computable strongBoundInternal := ComputableNs2.computable_lem_840 aux_eq_lem_16548

theorem aux_eq_lem_13083 {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_lem_662 {G B : ℕ → ℕ} (hB : B = aux_sym_1727^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact aux_sym_1529 _ ih

theorem aux_eq_lem_7489 : auxDef_8252 = aux_sym_1727^[7] auxDef_10187 :=
  aux_eq_lem_13083 aux_sym_1727 aux_eq_lem_11087 ComputableNs2.aux_eq_lem_4497

theorem computable_lem_59 : Computable auxDef_8252 :=
  computable_lem_662 aux_eq_lem_7489 (computable_lem_288 aux_sym_1529)

theorem aux_lem_27177 : AuxNs156 5 auxDef_8637 strongBoundInternal :=
  ComputableNs2.aux_lem_2808 aux_eq_lem_16548 (by norm_num)

theorem aux_lem_28748 {G B : ℕ → ℕ} (h : AuxNs156 5 G B) (fibre : auxDef_1089 G) : numberFieldPolyFinrankDef_41 B :=
  (AuxNs6255.aux_lem_22870 _ _ h).1 fibre

theorem aux_lem_30672 : numberFieldPolyFinrankDef_41 strongBoundInternal := aux_lem_28748 aux_lem_27177 aux_lem_18364

structure AuxStruct218 (B : ℕ → ℕ) : Prop where
  degree : numberFieldFinrankDef_15 B
  aux_sym_3472 : numberFieldPolyFinrankDef_11 B
  aux_sym_3758 : Integral.numberFieldPolyFinrankDef_9 B
  line : AuxNs2440.AuxNs6350 (B 0)
  aux_sym_2811 : AuxNs2440.AuxNs3486 (B 0)
  aux_sym_5250 : AuxNs4487.euclideanDef_8 (B 0)

theorem aux_lem_31793 {G B : ℕ → ℕ} (hB : B = aux_sym_1727^[7] G) (h : aux_sym_8606 G) (all : auxDef_3679 G) : AuxStruct218 B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → AuxNs156 k (aux_sym_1727^[i] G) (aux_sym_1727^[n] G) := fun i k n hn => ⟨h.aux_sym_9103 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.aux_sym_4452 (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → auxDef_8823 (aux_sym_1727^[n] G) := fun n hn =>
    (aux_lem_28149 (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (AuxNs6255.aux_lem_22870 _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have h_step_6337 := (AuxNs6255.aux_lem_22870 _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have h_step_45133 := AuxNs4487.aux_lem_31807 _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨h_step_6337.1, h_step_6337.2, (ComputableNs2.aux_lem_22870 _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, h_step_45133.1, h_step_45133.2,
    AuxNs4487.aux_lem_30662 (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem aux_sym_8652 : AuxStruct218 auxDef_8252 :=
  aux_lem_31793 aux_eq_lem_7489 ComputableNs2.aux_lem_20451 AuxNs2929.aux_lem_30288

theorem aux_lem_18481 : numberFieldFinrankDef_15 auxDef_8252 := aux_sym_8652.degree

theorem aux_lem_12664 : numberFieldPolyFinrankDef_11 auxDef_8252 := aux_sym_8652.aux_sym_3472

theorem aux_lem_14108 : Integral.numberFieldPolyFinrankDef_9 auxDef_8252 := aux_sym_8652.aux_sym_3758

theorem aux_lem_18952 : AuxNs2440.AuxNs6350 (auxDef_8252 0) := aux_sym_8652.line

theorem aux_lem_16112 : AuxNs2440.AuxNs3486 (auxDef_8252 0) := aux_sym_8652.aux_sym_2811

theorem aux_lem_7403 : AuxNs4487.euclideanDef_8 (auxDef_8252 0) := aux_sym_8652.aux_sym_5250

theorem aux_lem_10445 : polyDef_115 := ComputableNs2.aux_lem_28248.1

theorem aux_lem_26569 : finrankSubmoduleAlgHomDef := ComputableNs2.aux_lem_28248.2

theorem aux_le_lem_5112 (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), AuxNs699 F K ∧ 2 ≤ aux_sym_2928 F K ∧
      AuxNs6188 (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.polyDef_66 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.aux_lem_6790 F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.aux_lem_14069 (aux_lem_27956 aux_lem_5960 aux_decl_175) (aux_lem_28119 aux_decl_175)
    aux_decl_175 F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end aux_sym_5167.CurveBoundsInternal
