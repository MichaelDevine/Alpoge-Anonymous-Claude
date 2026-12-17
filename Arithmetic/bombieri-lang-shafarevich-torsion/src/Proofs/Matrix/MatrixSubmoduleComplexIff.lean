import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.Matrix.MatrixSubmoduleSubgroup

namespace AuxNs4304.AuxNs98.AuxNs4974

open AuxNs2092.K aux_sym_1701 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem aux_iff_lem_123 {z : Fin g → ℂ} : z ∈ auxDef_170 Ω ↔ ∃ l, aux_sym_5201 Ω (aux_sym_5846 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      aux_sym_5201 Ω (aux_sym_5846 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [aux_sym_5201, aux_sym_5846, aux_sym_822, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, aux_sym_6589⟩ => ⟨_, (e v).symm.trans aux_sym_6589⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem aux_eq_lem_10243 (b : aux_sym_6119 (Fin g) 2) {l : aux_sym_9092 (Fin g)} (hl : l ∈ AuxStruct291 (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * aux_sym_4960 (aux_sym_9366 b) l = z := by
  obtain ⟨m, rfl⟩ := aux_iff_lem_994.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [aux_sym_4960, aux_sym_9366, auxDef_9362, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem aux_lem_17070 (h_step_54887 : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) 2) :
    AuxNs3529 Ω (AuxStruct291 (Fin g)) (2 ^ 2) (aux_sym_167 Ω 2 (aux_sym_9366 b)) := by
  have := aux_lem_1884 (h_step_54887.aux_sym_5811.aux_sym_79 h_step_54887 (aux_sym_152 (aux_sym_9366 b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := aux_eq_lem_10243 b hl
  rw [complex_eq_lem_400 h_step_54887 even_two hl, hz, aux_sym_6445.eq_of_complex_lem_13 (t := 0) z (by simp)]
  simp [ex]

theorem aux_lem_11871 (h_step_54887 : aux_sym_4990 Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ aux_sym_5846 l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    AuxNs3529 Ω (AuxStruct291 (Fin g)) (2 ^ 2) F₁ ∧ AuxNs3529 Ω (AuxStruct291 (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have aux_sym_3836 : ∀ a b, aux_sym_167 Ω 2 (aux_sym_9366 b) a = aux_sym_317 2 Ω a b := fun a b => by rw [aux_sym_167, aux_sym_5661]; rfl
  have E := aux_lem_1779 h_step_54887 even_two two_ne_zero
  obtain ⟨P, hP⟩ := h_step_54887.aux_lem_29120
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, aux_sym_317 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [h_step_54887.aux_eq_lem_3278]
    exact smul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, aux_sym_317 2 Ω 0 b₀ * aux_sym_317 2 Ω y b - aux_sym_317 2 Ω 0 b * aux_sym_317 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : aux_sym_317 2 Ω y = (aux_sym_317 2 Ω y b₀ / aux_sym_317 2 Ω 0 b₀) • aux_sym_317 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [h_step_54887.aux_eq_lem_3278, h_step_54887.aux_eq_lem_3278, smul_smul, ← eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show aux_sym_5201 Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := aux_iff_lem_123.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, aux_sym_167 Ω 2 (aux_sym_9366 b) ∈ matrixSubmoduleComplexDef_3 Ω (AuxStruct291 (Fin g)) (2 ^ 2) := aux_lem_17070 h_step_54887
  refine ⟨aux_sym_317 2 Ω 0 b₀ • aux_sym_167 Ω 2 (aux_sym_9366 b) - aux_sym_317 2 Ω 0 b • aux_sym_167 Ω 2 (aux_sym_9366 b₀), aux_sym_167 Ω 2 (aux_sym_9366 b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, aux_sym_3836]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, aux_sym_3836] using hb
  · rwa [aux_sym_3836]

end AuxNs4304.AuxNs98.AuxNs4974
