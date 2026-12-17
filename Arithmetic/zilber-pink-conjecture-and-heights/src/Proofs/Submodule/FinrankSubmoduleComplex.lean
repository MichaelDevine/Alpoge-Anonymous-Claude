import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix

set_option autoImplicit false
namespace aux_sym_2859

private def submoduleComplexFinsetDef_2 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • aux_sym_529 ω + aux_sym_529 a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j a ha,
      hζ j a ha, add_zero]
  zero_mem' := by
    intro j a ha
    simp
  smul_mem' := by
    intro c ξ hξ j a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hξ j a ha, mul_zero]

private lemma le_of_complex_lem_62 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    submoduleComplexFinsetDef_2 r f L ω (n + 1) ≤ submoduleComplexFinsetDef_2 r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have aux_sym_2202 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [aux_sym_2202] at h
  exact h

theorem aux_decl_648 : AuxNs76 → aux_sym_8648 → aux_sym_8862 := by
  intro hA1 aux_sym_1810 ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := submoduleComplexFinsetDef_2 r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (le_of_complex_lem_62 r f L ω)
  have aux_sym_8036 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_step_12211, h_step_15142⟩ := hξ n
    have hmem : ξ ∈ V n := h_step_15142
    rw [h, Submodule.mem_bot] at hmem
    exact h_step_12211 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have aux_sym_3246 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_step_15498, h_step_12211⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (aux_sym_8036 n₀)
  obtain ⟨W', hW', aux_sym_6647⟩ := aux_sym_1810 ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => aux_sym_3246 n h_step_15498 j a ha)
  exact ⟨ξ, h_step_12211, fun x hx => aux_sym_6647 x (hW.2 hW' hx)⟩

end aux_sym_2859
