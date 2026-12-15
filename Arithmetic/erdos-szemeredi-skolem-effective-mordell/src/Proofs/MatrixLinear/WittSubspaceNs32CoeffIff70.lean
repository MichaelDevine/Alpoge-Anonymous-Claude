module

public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

@[expose] public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {F : CoreArithmeticNs1146 k A}

private theorem coeff_iff_lem_70 {n : ℕ} {G : A[X]} :
    G ∈ submoduleDef_124 F n ↔ ∀ j, (j ≤ n → G.coeff j ∈ F.level (n - j)) ∧ (n < j → G.coeff j = 0) :=
  Iff.rfl

private theorem coeff_mem_lem_22 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ submoduleDef_124 F m)
    (hH : H ∈ submoduleDef_124 F n) : G.coeff a * H.coeff b ∈ F.level (m + n - (a + b)) := by
  rw [coeff_iff_lem_70] at hG hH
  rcases le_or_gt a m with ha | ha
  · rcases le_or_gt b n with hb | hb
    · have h := F.mul_mem ((hG a).1 ha) ((hH b).1 hb)
      rwa [show m - a + (n - b) = m + n - (a + b) by omega] at h
    · simp [(hH b).2 hb]
  · simp [(hG a).2 ha]

private theorem coeff_eq_zero_lem_300 {m n a b : ℕ} {G H : A[X]} (hG : G ∈ submoduleDef_124 F m)
    (hH : H ∈ submoduleDef_124 F n) (h : m + n < a + b) : G.coeff a * H.coeff b = 0 := by
  rw [coeff_iff_lem_70] at hG hH
  rcases le_or_gt a m with ha | ha
  · simp [(hH b).2 (by omega)]
  · simp [(hG a).2 ha]

theorem coeff_abs_eq_lem_4 : MonoStruct := by
  intro k A _ _ _ F
  refine ⟨fun m n hmn G hG => ?_, ?_, fun m n G H hG hH => ?_⟩
  · rw [coeff_iff_lem_70] at hG ⊢
    refine fun j => ⟨fun hj => ?_, fun hj => (hG j).2 (by omega)⟩
    rcases le_or_gt j m with h | h
    · exact F.mono (by omega) ((hG j).1 h)
    · simp [(hG j).2 h]
  · rw [coeff_iff_lem_70]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · simpa [Nat.le_zero.mp hj] using F.one_mem
    · simp [coeff_one, hj.ne']
  · rw [coeff_iff_lem_70]
    refine fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · rw [coeff_mul]
      refine Submodule.sum_mem _ fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      exact coeff_mem_lem_22 hG hH
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => coeff_eq_zero_lem_300 hG hH ?_
      rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]

end Arithmetic2.CurveReduction.WittSubspaceNs32
