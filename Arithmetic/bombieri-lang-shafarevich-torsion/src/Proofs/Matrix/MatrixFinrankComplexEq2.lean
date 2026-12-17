import Mathlib
import Proofs.General.LogLe2
set_option autoImplicit false

namespace aux_sym_2859
open Matrix

private lemma eq_of_matrix_lem_436 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    aux_sym_165 E (aux_sym_529 a) (aux_sym_529 b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [aux_sym_165, aux_sym_529, dotProduct, mulVec, Matrix.map_apply]

private lemma of_matrix_lem_184 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (aux_sym_53 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← eq_of_matrix_lem_436]
  have h1 : aux_sym_53 2 a = (1 / 2 : ℝ) • aux_sym_529 a := by
    ext i; simp [aux_sym_53, aux_sym_529]; ring
  have h2 : aux_sym_529 (2 • b') = (2 : ℝ) • aux_sym_529 b' := by
    ext i; simp [aux_sym_529]
  rw [h1, h2]
  simp only [aux_sym_165, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem aux_lem_15437 : AuxNs76 → aux_sym_2246 → aux_sym_8862 → aux_sym_11020 → intermediateFieldMatrixFinrankDef_2 := by
  intro hA1 aux_sym_2752 aux_sym_8179 aux_sym_6041 ι _ _ R₀ hR hκ
  obtain ⟨c, aux_sym_8407, hc⟩ := aux_lem_21962 (Fintype.card ι) R₀ hR hκ
  refine ⟨c, aux_sym_3620.up aux_sym_8407, ?_⟩
  clear aux_sym_8407 hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' h_step_10567 h_step_36067 hω h_step_2164 h_step_43967 hW
  have aux_sym_6080 : aux_sym_529 ω ≠ 0 := by
    intro h
    apply h_step_2164
    funext i
    simpa [aux_sym_529] using congrFun h i
  have hs : 0 < aux_sym_1914 E J (aux_sym_529 ω) := hθ.aux_sym_5331.pos _ aux_sym_6080
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (aux_sym_1914 E J (aux_sym_529 ω)) hdom.nonneg hs
  have h_step_32633 : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * aux_sym_1065 E (y i) θ x = 0 := by
    intro y hy
    exact aux_sym_8179 ι E J _ (fun i => aux_sym_1065 E (y i) θ) L N' ω W hN' h_step_10567
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.aux_sym_5811) hW
      (aux_sym_2752 ι E J θ k η L N' M ω y hθ hdom hN' h_step_10567 hω h_step_2164 h_step_43967 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, aux_sym_6035, hδr, hδ⟩ :=
    aux_sym_6041 ι E θ L W _ hθ.aux_sym_5331.aux_sym_3752 ⟨aux_sym_53 2 a, of_matrix_lem_184 E L h_step_36067 a, ha⟩ h_step_32633
  refine ⟨δ, aux_sym_6035, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end aux_sym_2859

