import Proofs.MatrixLinear.Data2Mul

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem sum_eq_lem_1562 : IsArtinGaloisEqPred640 := by
  intro _ artin_galois_le_lem_818 polynomial_rings_eq_lem_2330 k K _ _ _ _ X s b hb z w r f hf
  have lin (J : ℕ × ℕ × ℕ) (matrix_eq_zero_lem_168 : (J.1 : k) ∉ Set.range b) (f : Fin r → K) (hf : LinearRecurrenceNs4 X w f) (a : Fin r → k) :
      core_arithmetic_iff_lem_726 X z J (∑ i, a i • f i) = ∑ i, a i * core_arithmetic_iff_lem_726 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := artin_galois_le_lem_818 k K X s b hb z J w matrix_eq_zero_lem_168
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i), smul_eq_mul]
  refine ⟨fun hz => ?_, fun J matrix_eq_zero_lem_168 hd => ⟨?_, fun f' hf' h => hd ?_, fun φ hφ ψ hψ h => ?_⟩⟩
  · let C : Set (Fin r → k) := {c | ∃ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b ∧ c = fun i => core_arithmetic_iff_lem_726 X z J (f i)}
    have top : Submodule.span k C = ⊤ := by
      by_contra h
      obtain ⟨l, convexMeasureDef_642, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
        (polynomial_rings_eq_lem_2330 k K X s b hb z w hz _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i))
          fun J matrix_eq_zero_lem_168 => by
            have := hl (Submodule.subset_span ⟨J, matrix_eq_zero_lem_168, rfl⟩)
            rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
            rw [lin J matrix_eq_zero_lem_168 f hf]
            exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
      exact convexMeasureDef_642 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
    have ex := Submodule.exists_fun_fin_finrank_span_eq k C
    rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
    obtain ⟨g, g1, -, g2⟩ := ex
    choose J matrix_eq_zero_lem_168 hg using g1
    refine ⟨J, matrix_eq_zero_lem_168, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
    convert g2 using 1
    exact funext fun j => (hg j).symm
  · refine ⟨_, LinearRecurrenceNs4.mul hf (c := (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f i))⁻¹) ?_, fun i j => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [lin _ (matrix_eq_zero_lem_168 j) f hf, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hd.isUnit]
      rfl
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hf'.2 ▸ LinearRecurrenceNs4.convex_measure_mem_lem_12 hf i)
    have : (Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f i)) = Matrix.of g * Matrix.of fun i j => core_arithmetic_iff_lem_726 X z (J j) (f' i) := by
      ext i j
      rw [Matrix.of_apply, ← hg, lin _ (matrix_eq_zero_lem_168 j) f' hf']
      rfl
    rw [this, Matrix.det_mul, h, mul_zero]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hφ)
    obtain ⟨a', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hψ)
    have : a - a' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd (by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact funext fun j => (lin _ (matrix_eq_zero_lem_168 j) f hf a).symm.trans ((h j).trans (lin _ (matrix_eq_zero_lem_168 j) f hf a')))
    rw [sub_eq_zero.mp this]

end Arithmetic2.Parshin.Data2
