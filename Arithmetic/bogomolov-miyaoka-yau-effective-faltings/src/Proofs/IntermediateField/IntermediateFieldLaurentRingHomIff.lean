import Proofs.IntermediateField.IntermediateFieldLaurentAlgHomIff

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem aux_iff_lem_900 (hy : laurentAlgHomDef_5 j y) (h : (j y).order < 0) (f : K) :
    laurentAlgHomDef_5 j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [alg_hom_iff_lem_61]
  exact ⟨fun hf P hP h_step_49800 => hf P hP ⟨y, h_step_49800, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem iff_of_alg_hom_lem_32 (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : laurentAlgHomDef_5 j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, aux_eq_lem_16077 j h0 (inv_ne_zero (pow_ne_zero m hy)), aux_eq_lem_3735, aux_eq_lem_5846]
      omega
  rw [alg_hom_iff_lem_61, ← key]
  refine ⟨fun H => ?_, fun H P hP h_step_49800 => ?_⟩
  · obtain ⟨P, hP⟩ := aux_iff_lem_1229 j
    refine (hP _).1 (H P (fun a => (hP _).2 (alg_hom_lem_58 j a).ge) ((hP _).2 ?_))
    rw [aux_eq_lem_3735]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem h_step_49800 m)
    · exact hp P hP (fun z h_step_7754 => not_lt.1 fun h => hz ⟨z, h_step_7754, h⟩) _ H

theorem aux_le_lem_2253 {g : ℕ} (hg : auxDef_11259 k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : laurentAlgHomDef_5 j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := alg_hom_mem_lem_46 hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z h_step_7754 => not_lt.1 fun h => hz ⟨z, h_step_7754, h⟩) _ (not_le.1 h).le
  exact h (alg_hom_lem_58 j a).le

theorem aux_lem_16097 (hr : ∀ z, z ∈ regularOff_2 j ↔ ∃ f, laurentAlgHomDef_5 j f ∧ j f = z) (hy : laurentAlgHomDef_5 j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (regularOff_2 j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* regularOff_2 j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (regularOff_2 j)
      fun f => (hr _).2 ⟨f, (aux_iff_lem_900 hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (aux_iff_lem_900 hy h _).1 hf⟩, Subtype.ext hz⟩

end aux_sym_5167.aux_sym_7962.Field
