module

public import Proofs.Convex.ConvexMeasureIntegrable
public import Proofs.Convex.ConvexMatrixTendstoMem

@[expose] public section

open scoped ENNReal

noncomputable section

namespace aux_sym_4249.AuxNs6456
open aux_sym_223 AuxNs227

variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem aux_ne_lem_121 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.aux_sym_3054 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (aux_ne_lem_109 ho hφ) (T.aux_le_lem_9646 S le_sup_right)

theorem aux_le_lem_7729 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.aux_sym_3054 φ Z) ≤ T.rel X (T.aux_sym_3054 φ Y) + T.rel Y (T.aux_sym_3054 φ Z) := by
  refine (T.aux_le_lem_7259 X (T.aux_sym_3054 φ Y) _).trans_eq (congrArg _ ?_)
  rw [aux_sym_3054, sup_comm]
  exact T.aux_eq_lem_8750 le_sup_right Y

theorem aux_le_lem_9290 (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.aux_le_lem_7259 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.aux_le_lem_420 S S' X)))

private theorem aux_le_lem_4895 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.aux_le_lem_7259 X (X ⊓ Y') _).trans ?_
  rw [T.fld_2898, add_comm]
  exact add_le_add (T.aux_le_lem_8682 X Y Y') le_rfl

private theorem ennreal_eq_lem_26 (h : T.AuxNs94 S) (hφ : 0 ≤ φ) :
    T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.aux_sym_332 S) := by
  rw [← ennreal_eq_lem_6 h.2.1 hφ, (aux_iff_lem_1072 h.1 h.2.1).1 h φ hφ]

private theorem aux_le_lem_4858 (S : T.Sub ι) : 0 ≤ T.aux_sym_332 S := ENNReal.toReal_nonneg

private theorem aux_lem_3136 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (hB : T.AuxNs94 B)
    (rk : T.aux_sym_332 B + T.aux_sym_332 (S ⊓ S') = T.aux_sym_332 S + T.aux_sym_332 S') (hφ : 0 ≤ φ) :
    T.rel B (T.aux_sym_9569 φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.aux_sym_9569 φ (T.o.pow ι)) =
      T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) + T.rel S' (T.aux_sym_9569 φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (aux_le_lem_4858 X)
  rw [ennreal_eq_lem_26 h hφ, ennreal_eq_lem_26 h' hφ, ennreal_eq_lem_26 hB hφ, ennreal_eq_lem_26 (h.aux_decl_208 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem aux_le_lem_1238 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (hB : T.AuxNs94 B)
    (rk : T.aux_sym_332 B + T.aux_sym_332 (S ⊓ S') = T.aux_sym_332 S + T.aux_sym_332 S') (hφ : 0 ≤ φ) :
    T.rel (T.aux_sym_3054 φ S ⊓ T.aux_sym_3054 φ S') (T.aux_sym_3054 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := aux_eq_lem_4163 (S := T.aux_sym_3054 φ S ⊓ T.aux_sym_3054 φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have aux_sym_4634 := T.aux_eq_lem_11512 (A := T.aux_sym_3054 φ S) (B := T.aux_sym_3054 φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, aux_sym_3054, aux_sym_3054, T.aux_eq_lem_15046, T.aux_eq_lem_15046, ← sup_sup_distrib_right, T.aux_eq_lem_15046,
    ← aux_lem_3136 h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (aux_ne_lem_109 (h.aux_decl_208 h').2.1 hφ)] at aux_sym_4634
  have triangle := T.aux_le_lem_7259 B (S ⊔ S') (T.aux_sym_9569 φ (T.o.pow ι))
  rw [aux_sym_4634, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (aux_ne_lem_109 (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem aux_le_lem_2392 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (hB : T.AuxNs94 B)
    (rk : T.aux_sym_332 B + T.aux_sym_332 (S ⊓ S') = T.aux_sym_332 S + T.aux_sym_332 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.aux_sym_3054 φ (S ⊓ S')) ≤ T.rel X (T.aux_sym_3054 φ S) + T.rel X (T.aux_sym_3054 φ S') + T.rel B (S ⊔ S') :=
  (T.aux_le_lem_7259 X (T.aux_sym_3054 φ S ⊓ T.aux_sym_3054 φ S') _).trans
    (add_le_add (aux_le_lem_4895 X _ _) (aux_le_lem_1238 h h' hB rk hφ))

theorem ennreal_le_lem_13 (h' : T.AuxNs94 S') (hB : T.AuxNs94 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.aux_sym_332 B - T.aux_sym_332 S')) ≤ T.rel S (T.aux_sym_3054 φ S') + T.rel B (S ⊔ S') := by
  have split := aux_eq_lem_4163 le φ
  rw [ennreal_eq_lem_26 hB hφ, ennreal_eq_lem_26 h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (aux_le_lem_4858 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.aux_sym_3054 φ S') = 0 := T.aux_sym_7315 le_sup_left
  simpa only [zero, add_zero] using aux_le_lem_9290 B S S' (T.aux_sym_3054 φ S')

end aux_sym_4249.AuxNs6456
