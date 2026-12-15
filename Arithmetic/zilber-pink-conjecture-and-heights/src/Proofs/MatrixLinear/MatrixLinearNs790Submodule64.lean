import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6

set_option autoImplicit false
namespace MatrixLinearNs790

private def submoduleDef_64 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • artinGaloisDef_98 ω + artinGaloisDef_98 a) = 0}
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

private lemma matrix_linear_le_lem_1282 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    submoduleDef_64 r f L ω (n + 1) ≤ submoduleDef_64 r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have matrix_linear_exists_lem_288 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [matrix_linear_exists_lem_288] at h
  exact h

theorem matrix_linear_eq_lem_5062 : CombinatoricsGraphNs6 → PolynomialRingsNs1828 → PolynomialRingsNs1868 := by
  intro hA1 val_fld_918 ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := submoduleDef_64 r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (matrix_linear_le_lem_1282 r f L ω)
  have coeff_ne_zero_of_val_lem : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, h_ne_zero_hyp_416, h_step_hyp_17156⟩ := hξ n
    have hmem : ξ ∈ V n := h_step_hyp_17156
    rw [h, Submodule.mem_bot] at hmem
    exact h_ne_zero_hyp_416 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have core_arithmetic_eq_lem_7230 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, h_mem_hyp_1266, h_ne_zero_hyp_416⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (coeff_ne_zero_of_val_lem n₀)
  obtain ⟨W', hW', witt_subspace_eq_zero_lem_174⟩ := val_fld_918 ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => core_arithmetic_eq_lem_7230 n h_mem_hyp_1266 j a ha)
  exact ⟨ξ, h_ne_zero_hyp_416, fun x hx => witt_subspace_eq_zero_lem_174 x (hW.2 hW' hx)⟩

end MatrixLinearNs790
