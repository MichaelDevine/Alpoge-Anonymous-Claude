module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.Scheme.SchemeSheafNumberField2
public import Proofs.NumberField.NumberFieldPlaceAlgHomLe

@[expose] public section

namespace aux_sym_5167.AuxNs416
open AuxNs4790

theorem aux_lem_24193 : AuxNs3939 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := AuxNs3939.number_field_alg_hom_le_lem_3 k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨alg_hom_lem_211 _ c, P.aux_lem_450 c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, aux_sym_1264⟩ := (hL F).1 w (P.aux_sym_42 x) (P.aux_sym_42 y)
    obtain ⟨h2, h_step_47335, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨h_step_5111, h_step_47416, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_step_52851 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(aux_sym_5398 P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.aux_lem_4782 r₁ r₂, h_step_47335, h_step_47416]
    refine aux_sym_1264.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans h_step_5111) h_step_52851))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans h_step_52851) h_step_5111))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.aux_sym_42 x) (P.aux_sym_42 y)
    obtain ⟨-, h_step_47416, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_step_5111 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(aux_sym_5398 P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.aux_lem_10141 r₁ r₂, hmul, h_step_47416]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.aux_sym_42 y) 0).2.2.1 (zero_le_one.trans h_step_5111)

end aux_sym_5167.AuxNs416
