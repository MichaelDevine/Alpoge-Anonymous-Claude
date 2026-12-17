import Proofs.MvPolynomial.MvpolyExpLogDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7037

structure AuxNs4607 where
  val : ℝ

abbrev aux_decl_401 (x : ℝ) : AuxNs4607 := ⟨x⟩

instance : AuxNs32 AuxNs4607 := ⟨fun x => sz x.val + sz x.val⁻¹⟩

namespace AuxNs5212
variable {α : Type} [AuxNs32 α]

theorem aux_lem_1230 {f : α → ℝ} (h : AuxNs5212 f) (h' : AuxNs5212 fun a => (f a)⁻¹) : AuxNs5212 fun a => aux_decl_401 (f a) := h.aux_sym_352 h'

@[fun_prop] theorem aux_lem_15245 {f : α → AuxNs4607} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).val :=
  h.aux_lem_20965 fun _ => Nat.le_add_right _ _

theorem aux_lem_8761 {f : α → AuxNs4607} (h : AuxNs5212 f) : AuxNs5212 fun a => (f a).val⁻¹ := h.aux_lem_20965 fun _ => Nat.le_add_left _ _

theorem aux_lem_10263 {f : α → ℝ} {g : α → AuxNs4607} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 fun a => f a / (g a).val :=
  hf.aux_lem_9962 hg.aux_lem_8761

theorem aux_lem_28723 (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : AuxNs5212 fun a => (f a)⁻¹ := (const (1 : ℝ)).aux_lem_20839 fun a => by
  rw [abs_inv, abs_of_nonneg (zero_le_one.trans (h a))]
  exact inv_le_one_of_one_le₀ (h a)

theorem aux_lem_3578 (f : α → ℕ) : AuxNs5212 fun a => (f a : ℝ)⁻¹ := (const (1 : ℝ)).aux_lem_20839 fun a => by
  rw [abs_inv, Nat.abs_cast]
  exact Nat.cast_inv_le_one _

theorem aux_lem_29364 {f : α → AuxNs4607} {g : α → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) (h : ∀ a, 1 ≤ g a) :
    AuxNs5212 fun a => aux_decl_401 ((f a).val / g a) :=
  aux_lem_1230 (hf.aux_lem_15245.aux_lem_9962 (aux_lem_28723 g h)) (by simpa using hg.aux_lem_10263 hf)

theorem choose {β : Type} [AuxNs32 β] {Q : α → β → Prop} {B : α → ℕ} (hB : AuxNs5212 B) (h : ∀ a, ∃ b, sz b ≤ B a ∧ Q a b) :
    ∃ c : α → β, AuxNs5212 c ∧ ∀ a, Q a (c a) := by
  choose c h1 h2 using h
  exact ⟨c, hB.aux_lem_20965 h1, h2⟩

end AuxNs5212

end aux_sym_5167.aux_sym_7037
