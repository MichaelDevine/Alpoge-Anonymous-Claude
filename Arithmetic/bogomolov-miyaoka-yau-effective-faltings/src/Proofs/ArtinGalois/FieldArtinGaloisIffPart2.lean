import Proofs.ArtinGalois.FieldArtinGaloisMemPart2

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem artin_galois_iff_lem_352 (hy : IsArtinGaloisExistsPred56 j y) (h : (j y).order < 0) (f : K) :
    IsArtinGaloisExistsPred56 j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [artin_galois_mem_lem_1216]
  exact ⟨fun hf P hP h_step_hyp_56252 => hf P hP ⟨y, h_step_hyp_56252, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem artin_galois_iff_lem_632 (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : IsArtinGaloisExistsPred56 j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, artin_galois_eq_lem_10218 j h0 (inv_ne_zero (pow_ne_zero m hy)), abs_eq_lem_364, coeff_iff_lem_36]
      omega
  rw [artin_galois_mem_lem_1216, ← key]
  refine ⟨fun H => ?_, fun H P hP h_step_hyp_56252 => ?_⟩
  · obtain ⟨P, hP⟩ := artin_galois_iff_lem_480 j
    refine (hP _).1 (H P (fun a => (hP _).2 (artin_galois_ne_zero_lem_178 j a).ge) ((hP _).2 ?_))
    rw [abs_eq_lem_364]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem h_step_hyp_56252 m)
    · exact hp P hP (fun z h_step_hyp_8818 => not_lt.1 fun h => hz ⟨z, h_step_hyp_8818, h⟩) _ H

theorem matrix_linear_le_lem_548 {g : ℕ} (hg : IsFinrankEventuallyPred k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : IsArtinGaloisExistsPred56 j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := artin_galois_mem_lem_1002 hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z h_step_hyp_8818 => not_lt.1 fun h => hz ⟨z, h_step_hyp_8818, h⟩) _ (not_le.1 h).le
  exact h (artin_galois_ne_zero_lem_178 j a).le

theorem artin_galois_prop_lem_1572 (hr : ∀ z, z ∈ regularOff j ↔ ∃ f, IsArtinGaloisExistsPred56 j f ∧ j f = z) (hy : IsArtinGaloisExistsPred56 j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (regularOff j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* regularOff j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (regularOff j)
      fun f => (hr _).2 ⟨f, (artin_galois_iff_lem_352 hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (artin_galois_iff_lem_352 hy h _).1 hf⟩, Subtype.ext hz⟩

end Arithmetic2.MilnorWood.Field
