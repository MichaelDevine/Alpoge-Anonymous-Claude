import Proofs.WittSubspace.SchemeSettingPolynomialRingsEq

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
namespace MatrixLinearNs1972
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem sum_eq_of_matrix_lem_76 {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    polynomial_rings_eq_lem_4394 (A * B) s = fun i => ∑ k, A i k • polynomial_rings_eq_lem_4394 B s k := by
  funext i
  simp only [polynomial_rings_eq_lem_4394, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matrix_det_eq_lem_282 {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem matrix_eq_of_sum_lem_16 {n : ℕ} (constantZero : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • polynomial_rings_eq_lem_4394 constantZero s k = m) :
    polynomial_rings_eq_lem_4394 (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * constantZero) s = Function.update (polynomial_rings_eq_lem_4394 constantZero s) i0 m := by
  rw [sum_eq_of_matrix_lem_76]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem fin_place_ideal_norm_exists_of_prime_spectrum_lem (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (constantZero : Matrix (Fin n) (Fin n) E)
    (h0 : CoreArithmeticNs3170 (FinitePlace.mk P) M0 s constantZero) :
    ∃ B, CoreArithmeticNs3170 (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P constantZero.det * Ideal.absNorm P.asIdeal := by
  have h_le_hyp_3340 := fin_place_submodule_finite_of_prime_spectrum_ideal_lem P M0 m hm hP
  obtain ⟨π, h_ideal_norm_ideal_eq_hyp_4, prop_fld_54⟩ := val_eq_lem_114 P
  set v := FinitePlace.mk P with h_step_hyp_52626
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at prop_fld_54; exact (inv_pos.mpr hN).ne' prop_fld_54.symm
  have h2 : p • m ∈ Submodule.span (core_arithmetic_mem_lem_4 v) (Set.range (polynomial_rings_eq_lem_4394 constantZero s)) := by
    rw [h0.2, ← fin_place_eq_lem_10]; exact Submodule.subset_span (hP π h_ideal_norm_ideal_eq_hyp_4)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with h_step_hyp_8686
  have hc' : ∑ i, c' i • polynomial_rings_eq_lem_4394 constantZero s i = p • m := by
    rw [← hc]; simp only [h_step_hyp_8686, fin_place_mem_lem_2]
  have h_exp_le_hyp_16 : ∀ i, v (c' i) ≤ 1 := fun i => (WittSubspaceNs106.complex_analytic_mem_lem_6 v _).mp (c i).2
  have matrix_inj_eq_lem_12 : ∑ i, (c' i / p) • polynomial_rings_eq_lem_4394 constantZero s i = m := by
    have e : ∀ i, (c' i / p) • polynomial_rings_eq_lem_4394 constantZero s i = p⁻¹ • (c' i • polynomial_rings_eq_lem_4394 constantZero s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply h_le_hyp_3340
    rw [← h0.2, ← matrix_inj_eq_lem_12]
    refine Submodule.sum_mem _ fun i _ => matrix_linear_mem_lem_2108 ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [WittSubspaceNs106.complex_analytic_mem_lem_6, map_div₀, prop_fld_54, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (h_exp_le_hyp_16 i) (fun h => hno ⟨i, h⟩)
    have := core_arithmetic_le_lem_718 P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at matrix_linear_eq_zero_lem_1390; exact zero_ne_one matrix_linear_eq_zero_lem_1390
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * constantZero, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, matrix_det_eq_lem_282]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [matrix_eq_of_sum_lem_16 constantZero s i0 _ m matrix_inj_eq_lem_12]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (polynomial_rings_eq_lem_4394 constantZero s) i0 m i = polynomial_rings_eq_lem_4394 constantZero s i := by simp [hi]
        rw [hri]
        have : polynomial_rings_eq_lem_4394 constantZero s i ∈ Submodule.span (core_arithmetic_mem_lem_4 v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (core_arithmetic_mem_lem_4 v) (Set.range (Function.update (polynomial_rings_eq_lem_4394 constantZero s) i0 m)) with hS
      have h_le_hyp_5492 : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have h_ne_hyp_92 : ∀ i, i ≠ i0 → polynomial_rings_eq_lem_4394 constantZero s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • polynomial_rings_eq_lem_4394 constantZero s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • polynomial_rings_eq_lem_4394 constantZero s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • polynomial_rings_eq_lem_4394 constantZero s k) (Finset.mem_univ i0)
      have e : polynomial_rings_eq_lem_4394 constantZero s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • polynomial_rings_eq_lem_4394 constantZero s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : polynomial_rings_eq_lem_4394 constantZero s i0 ∈ S := by
        rw [e]
        refine matrix_linear_mem_lem_2108 (fin_place_mem_lem matrix_linear_eq_zero_lem_1390) (sub_mem (matrix_linear_mem_lem_2108 (fin_place_ideal_mem_lem v π) h_le_hyp_5492)
          (Submodule.sum_mem _ fun k hk => matrix_linear_mem_lem_2108 (c k).2 (h_ne_hyp_92 k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, polynomial_rings_eq_lem_4394 constantZero s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact h_ne_hyp_92 i hi
      have prop_fld_1538 : Submodule.span (core_arithmetic_mem_lem_4 v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (prop_fld_1538 (Submodule.subset_span hy)) ?_
      rw [fin_place_eq_lem_10]; exact matrix_linear_mem_lem_2108 (fin_place_ideal_mem_lem v r) h_le_hyp_5492
  · rw [Matrix.det_mul, matrix_det_eq_lem_282]
    simp only [map_mul, map_div₀, matrix_linear_eq_zero_lem_1390, prop_fld_54, one_div, inv_inv]
    ring

end MatrixLinearNs1972
end Arithmetic2.Parshin.SchemeSetting
