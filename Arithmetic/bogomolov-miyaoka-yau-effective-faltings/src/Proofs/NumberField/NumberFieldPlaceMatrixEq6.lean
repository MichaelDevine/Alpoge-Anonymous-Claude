import Proofs.NumberField.NumberFieldPlaceValuation10

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
namespace AuxNs4876
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem sum_eq_of_matrix_lem_16 {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    aux_sym_6674 (A * B) s = fun i => ∑ k, A i k • aux_sym_6674 B s k := by
  funext i
  simp only [aux_sym_6674, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matrix_det_eq_lem_93 {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem matrix_eq_of_sum_lem {n : ℕ} (aux_sym_9577 : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • aux_sym_6674 aux_sym_9577 s k = m) :
    aux_sym_6674 (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * aux_sym_9577) s = Function.update (aux_sym_6674 aux_sym_9577 s) i0 m := by
  rw [sum_eq_of_matrix_lem_16]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem place_det_eq_of_matrix_lem_2 (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (aux_sym_9577 : Matrix (Fin n) (Fin n) E)
    (h0 : aux_sym_8606 (FinitePlace.mk P) M0 s aux_sym_9577) :
    ∃ B, aux_sym_8606 (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P aux_sym_9577.det * Ideal.absNorm P.asIdeal := by
  have h_step_12186 := place_submodule_lem P M0 m hm hP
  obtain ⟨π, h_step_35815, aux_sym_681⟩ := aux_lem_6237 P
  set v := FinitePlace.mk P with h_step_46596
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at aux_sym_681; exact (inv_pos.mpr hN).ne' aux_sym_681.symm
  have h2 : p • m ∈ Submodule.span (aux_decl_65 v) (Set.range (aux_sym_6674 aux_sym_9577 s)) := by
    rw [h0.2, ← alg_hom_eq_lem_126]; exact Submodule.subset_span (hP π h_step_35815)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with h_step_7631
  have hc' : ∑ i, c' i • aux_sym_6674 aux_sym_9577 s i = p • m := by
    rw [← hc]; simp only [h_step_7631, eq_of_place_lem_32]
  have h_step_8070 : ∀ i, v (c' i) ≤ 1 := fun i => (AuxNs621.aux_lem_556 v _).mp (c i).2
  have aux_sym_3133 : ∑ i, (c' i / p) • aux_sym_6674 aux_sym_9577 s i = m := by
    have e : ∀ i, (c' i / p) • aux_sym_6674 aux_sym_9577 s i = p⁻¹ • (c' i • aux_sym_6674 aux_sym_9577 s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply h_step_12186
    rw [← h0.2, ← aux_sym_3133]
    refine Submodule.sum_mem _ fun i _ => aux_lem_24988 ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [AuxNs621.aux_lem_556, map_div₀, aux_sym_681, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (h_step_8070 i) (fun h => hno ⟨i, h⟩)
    have := aux_le_lem_1003 P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at aux_sym_8999; exact zero_ne_one aux_sym_8999
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * aux_sym_9577, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, matrix_det_eq_lem_93]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [matrix_eq_of_sum_lem aux_sym_9577 s i0 _ m aux_sym_3133]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (aux_sym_6674 aux_sym_9577 s) i0 m i = aux_sym_6674 aux_sym_9577 s i := by simp [hi]
        rw [hri]
        have : aux_sym_6674 aux_sym_9577 s i ∈ Submodule.span (aux_decl_65 v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (aux_decl_65 v) (Set.range (Function.update (aux_sym_6674 aux_sym_9577 s) i0 m)) with hS
      have h_step_19773 : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have h_step_12431 : ∀ i, i ≠ i0 → aux_sym_6674 aux_sym_9577 s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • aux_sym_6674 aux_sym_9577 s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • aux_sym_6674 aux_sym_9577 s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • aux_sym_6674 aux_sym_9577 s k) (Finset.mem_univ i0)
      have e : aux_sym_6674 aux_sym_9577 s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • aux_sym_6674 aux_sym_9577 s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : aux_sym_6674 aux_sym_9577 s i0 ∈ S := by
        rw [e]
        refine aux_lem_24988 (mem_of_place_lem_5 aux_sym_8999) (sub_mem (aux_lem_24988 (alg_hom_mem_of_place_lem v π) h_step_19773)
          (Submodule.sum_mem _ fun k hk => aux_lem_24988 (c k).2 (h_step_12431 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, aux_sym_6674 aux_sym_9577 s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact h_step_12431 i hi
      have aux_sym_7333 : Submodule.span (aux_decl_65 v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (aux_sym_7333 (Submodule.subset_span hy)) ?_
      rw [alg_hom_eq_lem_126]; exact aux_lem_24988 (alg_hom_mem_of_place_lem v r) h_step_19773
  · rw [Matrix.det_mul, matrix_det_eq_lem_93]
    simp only [map_mul, map_div₀, aux_sym_8999, aux_sym_681, one_div, inv_inv]
    ring

end AuxNs4876
end aux_sym_5167.AuxNs6225.aux_sym_956
