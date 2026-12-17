import Proofs.MvPolynomial.MvpolySubmodulePrime12
import Proofs.WittVector.WittMvpolySubmoduleMem2

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (wittSubmoduleDef_3 auxDef_10147 auxDef_7454 auxDef_79 auxDef_11499 auxDef_2895 aux_decl_644 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (auxDef_2477)
open aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs1623 (aux_sym_3449 mem_of_submodule_lem_58 aux_sym_6652 aux_mem_lem_2213 mem_of_submodule_lem_63 aux_le_lem_6101)

private theorem aux_lem_32415 (q r s l m κ : ℕ) (τ : AuxNs4792 r → ℝ) :
    auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r) 0 =
      (auxDef_10147 q s l m + auxDef_79 s l m) * auxDef_3049 q r τ - auxDef_7454 r s l m * τ AuxNs4792.beta := by
  simp only [auxDef_13068, aux_sym_5167.AuxNs477.auxDef_3049, auxDef_3049, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem aux_lem_3216 : primeDef_193 := by
  intro h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_17529 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_36098 τ hτ
  obtain ⟨-, hS2, -⟩ := aux_le_lem_6101 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, aux_sym_3628, A, h1, h2⟩ := h_step_17529 h_step_37681 h_step_39765 h_step_33449 h_step_22260 q s l m κ r k hq hr hl hk p (aux_sym_1256.aux_sym_7932 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ h_step_36098
  have hc : 16 * auxDef_2477 q r s l m κ ≤ aux_decl_644 1 q r s l m κ := by unfold auxDef_2477; omega
  have h_step_54076 : (4 * auxDef_2477 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * auxDef_2477 q r s l m κ ≤ k by omega)
  have hN : (2 * auxDef_2477 q r s l m κ : ℝ) + auxDef_7454 r s l m + κ ≤ ((aux_decl_644 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * auxDef_2477 q r s l m κ + auxDef_7454 r s l m + κ ≤ aux_decl_644 1 q r s l m κ / 2 by omega)
  have h_step_26073 : ∀ j, aux_sym_3628 j ∈ aux_decl_887 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, h_step_3369, hlead⟩ := h2 j
    refine mem_of_submodule_lem_63 (j := 0) (γ := auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))
      (aux_sym_3449 hd (by linarith)) ?_ fun _ => mem_of_submodule_lem_58 le_sup_left (aux_sym_6652 h_step_54076) hlead
    rw [aux_lem_32415]
    exact h_step_3369 τ hτ
  have hy : aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
        aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) =
      auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m *
        aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j)]
  refine add_mem (mem_of_submodule_lem_58 le_sup_right (aux_sym_6652 (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * aux_sym_3628 j * A j =
    aux_sym_3628 j * (auxDef_8307 p (aux_sym_1256.aux_sym_7932 p) r m AuxNs4792.beta ^ auxDef_7454 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (h_step_26073 j))
    (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2213 m AuxNs4792.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
