module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing
public import Proofs.WittSubspace.WittSubspaceNs670WittSubspaceLe

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open SchemesCurvesPointsNs

theorem abs_eq_lem_1114 : WittSubspaceNs670 := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := WittSubspaceNs670.WittSubspaceStruct104 k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨schemes_curves_eq_lem_3922 _ c, P.polynomial_rings_eq_zero_lem_12 c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, matrix_linear_le_lem_250⟩ := (hL F).1 w (P.value_2 x) (P.value_2 y)
    obtain ⟨h2, h_step_hyp_53464, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨h_eq_hyp_858, h_step_hyp_53568, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_eq_hyp_9242 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(localRing P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.schemes_curves_eq_lem_556 r₁ r₂, h_step_hyp_53464, h_step_hyp_53568]
    refine matrix_linear_le_lem_250.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans h_eq_hyp_858) h_eq_hyp_9242))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans h_eq_hyp_9242) h_eq_hyp_858))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.value_2 x) (P.value_2 y)
    obtain ⟨-, h_step_hyp_53568, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_eq_hyp_858 := ((hL F).2.1 w N₁ 1).1
    refine ⟨(localRing P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.core_arithmetic_ne_zero_lem_250 r₁ r₂, hmul, h_step_hyp_53568]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.value_2 y) 0).2.2.1 (zero_le_one.trans h_eq_hyp_858)

end Arithmetic2.CompleteVarieties
