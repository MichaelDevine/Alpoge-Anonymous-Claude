import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_of_submodule_lem {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}
    {ν : V → ℝ≥0} {W : Submodule Ω V} (h : AbelianHeightsNs22 b ν W) {c : Ω} (hc : c ≠ 0) :
    AbelianHeightsNs22 b (fun q => ν q * b c) W := by
  obtain ⟨r, e, hs, he⟩ := h
  refine ⟨r, fun j => c⁻¹ • e j, ?_, ?_⟩
  · rw [Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.2 (inv_ne_zero hc)), hs]
  · intro a
    have hsum : ∑ i, a i • c⁻¹ • e i = ∑ i, (a i * c⁻¹) • e i :=
      Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    show ν (∑ i, a i • c⁻¹ • e i) * b c = _
    rw [hsum, he, NNReal.finset_sup_mul]
    congr 1
    funext i
    rw [map_mul, mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]

theorem artin_galois_eq_of_submodule_lem_6 {Ω V ι : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}
    (hN : IsContCompactNormExistsPred Ω V V b) {W : Submodule Ω V} {T : Finset ι} (hT : T.Nonempty) (ν : ι → V → ℝ≥0)
    (h : ∀ i ∈ T, AbelianHeightsNs22 b (ν i) W) : AbelianHeightsNs22 b (fun q => T.sup fun i => ν i q) W := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact (h a (Finset.mem_singleton_self a)).congr fun q _ => by simp
  | cons a s ha hs ih =>
    have hs' := hN.inter (ν a) (fun q => s.sup fun i => ν i q) W (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    exact hs'.congr fun q _ => by rw [Finset.sup_cons]; rfl

theorem artin_galois_eq_lem_1536 : IsArtinGaloisEqPred2100 := by
  intro hA h_step_hyp_31524 h_step_hyp_24732 L Ω F _ _ _ _ _ _ b S V hb hV s W hs hW
  have matrix_linear_eq_lem_7804 : V.ArtinGaloisNs206 b := h_step_hyp_24732 L Ω F b S V hb hV
  let T := Finset.univ.filter fun i => s i ≠ 0
  have hT : T.Nonempty := by
    by_contra h
    apply hs
    funext i
    by_contra hi
    exact h ⟨i, by simpa [T] using hi⟩
  have hi : ∀ i ∈ T, AbelianHeightsNs22 b (fun q => V.v i (q * s i)) W := by
    intro i h_mem_hyp_4128
    have hsi : s i ≠ 0 := (Finset.mem_filter.1 h_mem_hyp_4128).2
    obtain ⟨c, hc⟩ := (matrix_linear_eq_lem_7804.prop_fld_744 i).2 (s i)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact hsi ((Valuation.zero_iff _).1 hc)
    have h1 : AbelianHeightsNs22 b (V.v i) W := h_step_hyp_31524 L Ω F b hb (V.v i) (V.z i) (matrix_linear_eq_lem_7804.prop_fld_1822 i) W hW
    exact (artin_galois_eq_of_submodule_lem h1 hc0).congr fun q _ => by simp only [map_mul, hc]
  refine (artin_galois_eq_of_submodule_lem_6 (hA.norm Ω F F b) hT _ hi).congr fun q _ => ?_
  apply le_antisymm
  · exact Finset.sup_mono (Finset.filter_subset _ _)
  · refine Finset.sup_le fun i _ => ?_
    by_cases h : s i = 0
    · simp [h]
    · exact Finset.le_sup (f := fun i => V.v i (q * s i)) (by simp [T, h])

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
