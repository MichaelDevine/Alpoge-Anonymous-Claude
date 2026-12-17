module

public import Proofs.Measure.MeasureTendstoEventuallyLe10

@[expose] public section

noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]

theorem aux_le_lem_5883 {a b : L} (h : a ≤ b) : val a ≤ val b := aux_sym_5520 h

theorem aux_eq_lem_1684 (a b : L) : aux_decl_247 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := aux_sym_4634 a b
  unfold aux_decl_247
  linarith

theorem aux_le_lem_5217 (a b : L) : 0 ≤ aux_decl_247 a b := aux_le_lem_7355 a b

theorem aux_le_lem_10135 (a b : L) : |val a - val b| ≤ aux_decl_247 a b := aux_le_lem_3476 a b

theorem aux_le_lem_4009 (a b c : L) : aux_decl_247 (a ⊔ c) (b ⊔ c) + aux_decl_247 (a ⊓ c) (b ⊓ c) ≤ aux_decl_247 a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := aux_sym_4634 (a ⊔ b) c
  have aux_sym_1112 := aux_sym_4634 (a ⊓ b) c
  have l1 := aux_sym_5520 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have aux_sym_1247 := aux_sym_5520 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold aux_decl_247
  rw [e1, e2]
  linarith

theorem aux_le_lem_4938 (a b a' b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') + aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have h1 := aux_le_lem_4009 a b a'
  have h2 := aux_le_lem_4009 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem aux_le_lem_4194 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ aux_decl_247 a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (aux_le_lem_3476 _ _).trans (aux_le_lem_9678 a b u)

theorem aux_le_lem_10552 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := aux_sym_4634 (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := aux_sym_5520 (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem aux_le_lem_2061 (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := aux_sym_4634 (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := aux_sym_5520 (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end AuxStruct315

namespace aux_sym_7861
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_8696 {a : L} (h : val a ≤ 0) : a = ⊥ := aux_eq_lem_16269 h

theorem aux_eq_lem_4176 {a : L} (h : aux_sym_127 L ≤ val a) : a = ⊤ := aux_eq_lem_10454 h

end aux_sym_7861
end aux_sym_4249
