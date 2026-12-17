module

public import Proofs.Convex.ConvexMeasureIntegrable2
public import Proofs.Convex.ConvexMatrixTendstoMem2

@[expose] public section

open scoped ENNReal

noncomputable section

namespace aux_sym_4249.AuxNs6456
open aux_sym_223 AuxNs227

variable {T : aux_sym_223} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem aux_ne_lem_121 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.aux_sym_3054 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (aux_ne_lem_109 ho hφ) (T.aux_le_lem_9646 S le_sup_right)

theorem aux_le_lem_7729 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.aux_sym_3054 φ Z) ≤ T.rel X (T.aux_sym_3054 φ Y) + T.rel Y (T.aux_sym_3054 φ Z) :=
  (T.aux_le_lem_7259 X (T.aux_sym_3054 φ Y) _).trans_eq <| by
    rw [show T.aux_sym_3054 φ Y = _ ⊔ Y from sup_comm Y _, T.aux_eq_lem_8750 (C := T.aux_sym_3054 φ Z) le_sup_right]

theorem aux_le_lem_9290 (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.aux_le_lem_7259 B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.aux_le_lem_420 S S' X)))).trans_eq (add_comm _ _)

private theorem aux_le_lem_4895 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.aux_le_lem_7259 X (X ⊓ Y) _).trans
    (add_le_add (T.fld_2898 X Y).le (inf_comm Y Y' ▸ T.aux_le_lem_8682 X Y' Y))

private theorem ennreal_eq_lem_26 (h : T.AuxNs94 S) (hφ : 0 ≤ φ) :
    T.rel S (T.aux_sym_9569 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.aux_sym_332 S) :=
  (aux_eq_lem_2998 h hφ).trans (ennreal_eq_lem_12 h hφ)

private theorem aux_sym_2038 (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.aux_sym_332 S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem aux_le_lem_1238 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (hB : T.AuxNs94 B)
    (rk : T.aux_sym_332 B + T.aux_sym_332 (S ⊓ S') = T.aux_sym_332 S + T.aux_sym_332 S') (hφ : 0 ≤ φ) :
    T.rel (T.aux_sym_3054 φ S ⊓ T.aux_sym_3054 φ S') (T.aux_sym_3054 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold aux_sym_223.aux_sym_3054
  have hW := T.rel_add (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.aux_eq_lem_11512 (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.aux_eq_lem_15046, T.aux_eq_lem_15046, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.aux_eq_lem_15046, hW, T.aux_eq_lem_15046] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨aux_ne_lem_109 (sup_le h.2.1 h'.2.1) hφ, aux_ne_lem_109 (h.aux_decl_208 h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, ennreal_eq_lem_26 h hφ, ennreal_eq_lem_26 h' hφ,
    ← ENNReal.ofReal_add (aux_sym_2038 hφ _) (aux_sym_2038 hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (aux_sym_2038 hφ _) (aux_sym_2038 hφ _), ← ennreal_eq_lem_26 hB hφ,
    ← ennreal_eq_lem_26 (h.aux_decl_208 h') hφ]
  exact (add_le_add (T.aux_le_lem_7259 B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem aux_le_lem_2392 (h : T.AuxNs94 S) (h' : T.AuxNs94 S') (hB : T.AuxNs94 B)
    (rk : T.aux_sym_332 B + T.aux_sym_332 (S ⊓ S') = T.aux_sym_332 S + T.aux_sym_332 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.aux_sym_3054 φ (S ⊓ S')) ≤
      T.rel X (T.aux_sym_3054 φ S) + T.rel X (T.aux_sym_3054 φ S') + T.rel B (S ⊔ S') :=
  (T.aux_le_lem_7259 X (T.aux_sym_3054 φ S ⊓ T.aux_sym_3054 φ S') _).trans
    (add_le_add (aux_le_lem_4895 _ _ _) (aux_le_lem_1238 h h' hB rk hφ))

theorem ennreal_le_lem_13 (h' : T.AuxNs94 S') (hB : T.AuxNs94 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.aux_sym_332 B - T.aux_sym_332 S')) ≤ T.rel S (T.aux_sym_3054 φ S') + T.rel B (S ⊔ S') := by
  have e := aux_eq_lem_4163 le φ
  rw [ennreal_eq_lem_26 hB hφ, ennreal_eq_lem_26 h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (aux_sym_2038 hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.aux_le_lem_7259 B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.aux_eq_lem_8750 (C := T.aux_sym_3054 φ S') le_sup_left, add_comm]

end aux_sym_4249.AuxNs6456
