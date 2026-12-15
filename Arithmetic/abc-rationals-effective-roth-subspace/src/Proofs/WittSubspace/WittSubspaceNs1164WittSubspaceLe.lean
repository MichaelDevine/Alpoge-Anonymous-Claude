import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

section

namespace ExplicitBounds.WittSubspaceNs1164

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_norm_lem_2 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

theorem artin_galois_le_of_inf_place_lem_4 (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  WittSubspaceNs1164.witt_subspace_le_of_norm_lem_2 x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem artin_galois_le_of_inf_place_lem_2 (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

theorem finrank_card_abs_ne_zero_lem_2 : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

theorem abs_ne_zero_lem_86 {x : 𝓞 F} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

theorem norm_abs_eq_of_prod_lem_2 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end ExplicitBounds.WittSubspaceNs1164
