import Proofs.MvPolynomial.MvpolySubmodulePrime12
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 auxDef_2895 aux_decl_644 auxDef_4798 auxDef_9390 auxDef_12073 auxDef_13068)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs1871)

theorem aux_lem_12296 (h_step_37681 : AuxNs1871) (h_step_39765 : AuxNs1224) (h_step_33449 : AuxNs3484) (h_step_22260 : AuxNs4567)
    (h_step_17529 : AuxNs2924) (h_step_41544 : primeDef_193) (h_step_49823 : AuxNs1456) (h_step_49494 : AuxNs4280)
    (h_step_28045 : AuxNs3159) : primeCoeffDef_5 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) := by
    unfold auxDef_4798 auxDef_9390; positivity
  have hSB : aux_decl_644 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1)) := rfl
  have aux_sym_4352 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ auxDef_4798 1 q s l m κ (1 + 1) := by
      unfold auxDef_4798 auxDef_9390
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, aux_sym_8602, hhom, hδ, hmem⟩ := hC p (aux_sym_1256.aux_sym_7932 p) θ (r ^ 2) hθ aux_sym_4352 hκ
  refine ⟨auxDef_10147 q s l m + δ, ?_⟩
  have h_step_3248 : 2 * (aux_decl_644 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_step_41544 h_step_37681 h_step_39765 h_step_33449 h_step_22260 h_step_17529 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_step_49494 h_step_22260 h_step_49823 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ aux_sym_8602 hhom hδ
  obtain ⟨h2, h3⟩ := h_step_28045 q s l m κ r hq hr p (aux_sym_1256.aux_sym_7932 p) δ hδ τ hτ
  have key := aux_sym_5167.A.mem_of_submodule_lem_39 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_1256.aux_sym_7932 p))
      (mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r))
    (U := fun j _ => aux_sym_2528 p _ _ (X (auxDef_11101 r j)) ^ auxDef_10827 q s l m κ j)
    (F := fun j => if j = 0 then
      aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ auxDef_10147 q s l m * aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h)
      else aux_sym_2528 p (auxDef_994 r m) (aux_sym_1256.aux_sym_7932 p) (X AuxNs4792.aux_sym_1845 ^ (auxDef_10147 q s l m + δ)))
    (d := 1) le_rfl h_step_3248 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨aux_sym_5167.A.aux_le_lem_3137 (by exact_mod_cast hk) h2, h3⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
