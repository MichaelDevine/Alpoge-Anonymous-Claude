module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : AuxNs2057 k A}

private theorem coeff_iff_of_poly_lem_5 {n : ℕ} {G : A[X]} :
    G ∈ polySubmoduleCoeffDef F n ↔ ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem coeff_mem_of_poly_lem_2 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ polySubmoduleCoeffDef F m)
    (hH : H ∈ polySubmoduleCoeffDef F n) : G.coeff a * H.coeff b ∈ F.level (m + n - (a + b)) := by
  rw [coeff_iff_of_poly_lem_5] at hG hH
  rcases le_or_gt a m with ha | ha
  · rcases le_or_gt b n with hb | hb
    · have h := F.mul_mem ((hG a).1 ha) ((hH b).1 hb)
      rwa [show m - a + (n - b) = m + n - (a + b) by omega] at h
    · simp [(hH b).2 hb]
  · simp [(hG a).2 ha]

private theorem coeff_eq_zero_of_poly_lem_8 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ polySubmoduleCoeffDef F m)
    (hH : H ∈ polySubmoduleCoeffDef F n) (h : m + n < a + b) : G.coeff a * H.coeff b = 0 := by
  rw [coeff_iff_of_poly_lem_5] at hG hH
  rcases le_or_gt a m with ha | ha
  · simp [(hH b).2 (by omega)]
  · simp [(hG a).2 ha]

theorem aux_lem_4392 : polyDef_125 := by
  intro k A _ _ _ F
  refine ⟨fun m n hmn G hG => ?_, ?_, fun m n G H hG hH => ?_⟩
  · rw [coeff_iff_of_poly_lem_5] at hG ⊢
    refine fun j => ⟨fun hj => ?_, fun hj => (hG j).2 (by omega)⟩
    rcases le_or_gt j m with h | h
    · exact F.mono (by omega) ((hG j).1 h)
    · simp [(hG j).2 h]
  · rw [coeff_iff_of_poly_lem_5]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · simpa [Nat.le_zero.mp hj] using F.one_mem
    · simp [coeff_one, hj.ne']
  · rw [coeff_iff_of_poly_lem_5]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [coeff_mul]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      exact coeff_mem_of_poly_lem_2 hG hH
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => coeff_eq_zero_of_poly_lem_8 hG hH ?_
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

end aux_sym_5167.aux_sym_3096.AuxNs150
