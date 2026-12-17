module

public import Proofs.Measure.MeasureTendstoEventually7

@[expose] public section

noncomputable section
namespace aux_sym_4249

namespace AuxStruct315
variable {L : Type*} [Lattice L] [AuxStruct315 L]

theorem aux_le_lem_5883 {a b : L} (h : a ≤ b) : val a ≤ val b := AuxStruct315.strict.monotone h

theorem aux_eq_lem_1684 (a b : L) : aux_decl_247 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := AuxStruct315.aux_sym_4634 a b
  rw [aux_decl_247]; linarith

theorem aux_le_lem_5217 (a b : L) : 0 ≤ aux_decl_247 a b :=
  sub_nonneg.2 (aux_le_lem_5883 (inf_le_left.trans le_sup_left))

theorem aux_le_lem_10135 (a b : L) : |val a - val b| ≤ aux_decl_247 a b := by
  have h₁ := aux_le_lem_5883 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := aux_le_lem_5883 (inf_le_right : a ⊓ b ≤ b)
  rw [aux_eq_lem_1684, abs_le]
  constructor <;> linarith

theorem aux_le_lem_4009 (a b c : L) : aux_decl_247 (a ⊔ c) (b ⊔ c) + aux_decl_247 (a ⊓ c) (b ⊓ c) ≤ aux_decl_247 a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    aux_le_lem_5883 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    aux_le_lem_5883 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := AuxStruct315.aux_sym_4634 (a ⊔ b) c
  have h₄ := AuxStruct315.aux_sym_4634 (a ⊓ b) c
  rw [aux_decl_247, aux_decl_247, aux_decl_247, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem aux_le_lem_4938 (a b a' b' : L) :
    aux_decl_247 (a ⊔ a') (b ⊔ b') + aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ aux_decl_247 a b + aux_decl_247 a' b' := by
  have h₁ := aux_le_lem_4009 a b a'
  have h₂ := aux_le_lem_4009 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem aux_le_lem_4194 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ aux_decl_247 a b := by
  have h₁ := aux_le_lem_4009 a b u
  have h₂ := aux_le_lem_5217 (a ⊔ u) (b ⊔ u)
  have h₃ := aux_le_lem_10135 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem aux_le_lem_10552 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := AuxStruct315.aux_sym_4634 (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := aux_le_lem_5883 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem aux_le_lem_2061 (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := aux_le_lem_4194 u a b
  rw [aux_eq_lem_3923 h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end AuxStruct315

namespace aux_sym_7861
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_8696 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (AuxStruct315.aux_eq_lem_1841 bot_le (h.trans_eq aux_sym_7861.val_bot.symm)).symm

theorem aux_eq_lem_4176 {a : L} (h : aux_sym_127 L ≤ val a) : a = ⊤ := AuxStruct315.aux_eq_lem_1841 le_top h

end aux_sym_7861
end aux_sym_4249
