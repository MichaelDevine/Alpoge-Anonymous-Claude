import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 K K.P Filter Matrix
open aux_sym_10665 (aux_sym_4497 aux_decl_156)

theorem aux_eq_lem_15764 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem aux_lem_14548 {F : ℕ → ℕ} (cn : aux_sym_10665.auxDef_10560) (g : AuxStruct114 F) : auxDef_10560 (aux_sym_8270 F) := by
  intro D R b h l
  have := aux_sym_1728.aux_sym_10768 AuxNs366.aux_lem_6265 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : aux_sym_6058 (A 200 R) := (aux_sym_10768 h.1).aux_sym_8675 200
  have aux_sym_966 : A 1 (A 200 R) ≤ b := (aux_eq_lem_15764 200).trans_le ((aux_le_lem_3118 g R (j := 201) (i := 0) (k := 99)).trans (aux_le_lem_3286 g l))
  have d1 : aux_sym_6662 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * aux_decl_156 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, aux_sym_4497 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := aux_lem_13881 (aux_sym_10768 h.1) 200
  have d2 : aux_sym_6662 (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * aux_decl_156 D y := aux_lem_13881 (aux_sym_10768 h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * aux_decl_156 D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, aux_sym_4497 D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * aux_decl_156 D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy aux_sym_5826
    obtain ⟨aux_sym_6713, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * aux_decl_156 D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * aux_decl_156 D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * aux_decl_156 D y := by gcongr
      _ ≤ u * aux_decl_156 D y := by gcongr
  have r1 := aux_lem_25851 B d1 e1 aux_sym_966 (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact of_eventually_filter_lem_11 B d2 e2 (fun _ _ _ _ tt s y hy aux_sym_5826 => s y hy (aux_sym_5826.trans tt)) aux_sym_966 (norm_nonneg y) le_rfl y hy le_rfl

end aux_sym_4729.aux_sym_3388
