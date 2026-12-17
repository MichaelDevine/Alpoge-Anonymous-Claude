import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixRingHomZmod2
set_option autoImplicit false

namespace aux_sym_9716.P
open Matrix aux_sym_9078 MatrixRingHomNs2
theorem aux_sym_5776 : auxDef_727 := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, aux_sym_364 R (aux_sym_3452 (.refl _) (aux_sym_2758 finSumFinEquiv) (φ i) (φ' i)) = aux_sym_3452 _ _ (aux_sym_364 R (φ i)) (aux_sym_364 R (φ' i)) :=
    fun R _ i => aux_eq_lem_12761 _ _ _ _ Int.cast_zero
  refine ⟨g + g', aux_sym_3452 finSumFinEquiv finSumFinEquiv τ τ', aux_sym_3452 (.refl _) (.refl _) E E', fun i => aux_sym_3452 (.refl _) (aux_sym_2758 finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], aux_sym_178 _ s s', by rw [aux_eq_lem_10782, a, a', aux_eq_lem_3898], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [aux_eq_lem_13816 (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, aux_eq_lem_10782, aux_eq_lem_13952, Fin.sum_univ_eight, aux_eq_lem_8524]
  · rw [z, aux_sym_7631 _ s s', aux_eq_lem_3898, aux_eq_lem_13952, c, c', ← aux_eq_lem_13952 _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨aux_sym_3452 (aux_sym_2758 finSumFinEquiv) (aux_sym_2758 finSumFinEquiv) u u', ⟨_, aux_sym_6215 _ p p', fun N => (aux_eq_lem_12761 _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (aux_eq_lem_12761 _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, aux_eq_lem_13952, r, r', ← aux_eq_lem_13952 _ (.refl _)]; rfl⟩
end aux_sym_9716.P
