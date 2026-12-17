import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

section

namespace aux_sym_4781.AuxNs6657

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem le_of_ring_hom_complex_lem_2 (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

theorem le_of_place_lem_77 (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  AuxNs6657.le_of_ring_hom_complex_lem_2 x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem le_of_place_lem_76 (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

theorem finrank_alg_hom_eq_lem_7 : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

theorem norm_le_lem_86 {x : 𝓞 F} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

theorem alg_hom_complex_eq_lem_20 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end aux_sym_4781.AuxNs6657
