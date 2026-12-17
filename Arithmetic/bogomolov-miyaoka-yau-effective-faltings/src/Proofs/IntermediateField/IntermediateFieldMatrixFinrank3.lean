import Proofs.IntermediateField.IntermediateFieldMatrixDet12

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_19644 : auxDef_3901 := by
  intro _ aux_sym_2765 aux_sym_3644 k K _ _ _ _ X s b hb z w r f hf
  have lin (J : ℕ × ℕ × ℕ) (aux_sym_5952 : (J.1 : k) ∉ Set.range b) (f : Fin r → K) (hf : AuxNs146 X w f) (a : Fin r → k) :
      aux_sym_7527 X z J (∑ i, a i • f i) = ∑ i, a i * aux_sym_7527 X z J (f i) := by
    obtain ⟨μ, hμ⟩ := aux_sym_2765 k K X s b hb z J w aux_sym_5952
    rw [← hμ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 hf i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hμ _ (AuxNs146.aux_sym_208 hf i), smul_eq_mul]
  refine ⟨fun hz => ?_, fun J aux_sym_5952 hd => ⟨?_, fun f' hf' h => hd ?_, fun φ hφ ψ hψ h => ?_⟩⟩
  · let C : Set (Fin r → k) := {c | ∃ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b ∧ c = fun i => aux_sym_7527 X z J (f i)}
    have top : Submodule.span k C = ⊤ := by
      by_contra h
      obtain ⟨l, aux_sym_7933, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
      have h1 := Fintype.linearIndependent_iff.mp hf.1 (fun i => l fun j => if i = j then 1 else 0)
        (aux_sym_3644 k K X s b hb z w hz _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 hf i))
          fun J aux_sym_5952 => by
            have := hl (Submodule.subset_span ⟨J, aux_sym_5952, rfl⟩)
            rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
            rw [lin J aux_sym_5952 f hf]
            exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans this)
      exact aux_sym_7933 (LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [h1])
    have ex := Submodule.exists_fun_fin_finrank_span_eq k C
    rw [show finrank k (Submodule.span k C) = r by rw [top]; simp] at ex
    obtain ⟨g, g1, -, g2⟩ := ex
    choose J aux_sym_5952 hg using g1
    refine ⟨J, aux_sym_5952, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp ?_)).ne_zero⟩
    convert g2 using 1
    exact funext fun j => (hg j).symm
  · refine ⟨_, AuxNs146.mul hf (c := (Matrix.of fun i j => aux_sym_7527 X z (J j) (f i))⁻¹) ?_, fun i j => ?_⟩
    · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hd
    · rw [lin _ (aux_sym_5952 j) f hf, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul _ hd.isUnit]
      rfl
  · choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).mp (hf'.2 ▸ AuxNs146.aux_sym_208 hf i)
    have : (Matrix.of fun i j => aux_sym_7527 X z (J j) (f i)) = Matrix.of g * Matrix.of fun i j => aux_sym_7527 X z (J j) (f' i) := by
      ext i j
      rw [Matrix.of_apply, ← hg, lin _ (aux_sym_5952 j) f' hf']
      rfl
    rw [this, Matrix.det_mul, h, mul_zero]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hφ)
    obtain ⟨a', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hf.2 ▸ hψ)
    have : a - a' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hd (by
      rw [Matrix.sub_vecMul, sub_eq_zero]
      exact funext fun j => (lin _ (aux_sym_5952 j) f hf a).symm.trans ((h j).trans (lin _ (aux_sym_5952 j) f hf a')))
    rw [sub_eq_zero.mp this]

end aux_sym_5167.AuxNs6225.AuxStruct29
