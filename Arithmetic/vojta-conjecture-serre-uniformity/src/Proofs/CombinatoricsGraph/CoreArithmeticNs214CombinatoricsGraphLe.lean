module

public import Proofs.CoreArithmetic.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : CoreArithmeticNs1976 → TensorLiouvilleNs32 → ℕ → Prop}

private lemma combinatorics_graph_le_lem_120 {x d r c t : ℕ} {Ψ Φ prop_fld_2348 : ℝ} (hr : 0 < r) (hx : x ≤ prop_fld_2348) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * prop_fld_2348 ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * prop_fld_2348 ^ 2 := by gcongr

lemma combinatorics_graph_exists_lem_316 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : CoreArithmeticNs3622) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), CombinatoricsGraphNs734 𝒜 c nR N (combinatorics_graph_eq_lem_5482 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → CombinatoricsGraphNs734 𝒜 c' nR (N + 6 * B) (combinatorics_graph_eq_lem_5482 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, convexMeasureDef_462, V, h_card_le_hyp_308, ref, state, combinatorics_graph_prop_lem_1000, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (combinatorics_graph_eq_lem_5482 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) convexMeasureDef_462 V ref (inj_eq_lem_318 _)
    (fun k _ o => (combinatorics_graph_prop_lem_1000 k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl h_card_le_hyp_308 le_rfl le_rfl le_rfl
  · simpa using sum_le_lem_8 (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [AbelianHeightsNs314.convexMeasureDef_8] using sq ω hω

lemma combinatorics_graph_exists_lem_308 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, CoreArithmeticNs1660 hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := combinatorics_graph_exists_lem_316 D hr c
  obtain ⟨t, h1, core_arithmetic_eq_lem_23628, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K coreArithmeticDef_1150 s B prop_fld_2348 Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, h_step_hyp_17376, ⟨Y, _, e, h_step_hyp_38592, comm⟩, state, tensorLiouvilleDef_76⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, h_step_hyp_38592.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.core_arithmetic_le_lem_3390 h1) (tensorLiouvilleDef_76.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have h_step_hyp_26760 : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [h_step_hyp_26760]
  exact combinatorics_graph_le_lem_120 hr h_step_hyp_17376 tensorLiouvilleDef_76 hd

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
