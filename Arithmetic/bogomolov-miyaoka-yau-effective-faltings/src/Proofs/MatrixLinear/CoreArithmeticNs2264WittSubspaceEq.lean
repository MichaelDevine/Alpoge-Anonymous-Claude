import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace MatrixLinearNs2360

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem witt_subspace_eq_of_matrix_lem_110 (hN : IsContCompactNormExistsPred Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : MatrixLinearNs1310 b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    convex_measure_eq_lem_7024 Ω μ (fun i => ∑ j, M i j • y j) = b M.det * convex_measure_eq_lem_7024 Ω μ y := by
  choose Y hY using fun i => MatrixLinearNs1310.submodule_mem_lem_4 (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.matrix_prod_eq_lem_10 μ m φ (M * Matrix.of Y) hφ, h1, hN.matrix_prod_eq_lem_10 μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem tendsto_mono_exists_lem_4 (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : convex_measure_eq_lem_7024 Ω μ y ≤ convex_measure_eq_lem_7024 Ω μ' y := by
  unfold convex_measure_eq_lem_7024
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem matrix_le_lem_246 (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : convex_measure_eq_lem_7024 Ω μ y ≤ 1 := by
  unfold convex_measure_eq_lem_7024
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end MatrixLinearNs2360

theorem matrix_linear_eq_lem_4564 : IsMatrixLinearEqPred1930 := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c matrix_det_le_of_cont_lem
  obtain ⟨-, h_step_hyp_58786, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, h_le_hyp_9900, h_log_height_eq_hyp_10⟩, -⟩ := (hA.mean L Ω t hb).deriv_norm_eventually_lem C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, matrix_linear_eq_zero_lem_502] at h_log_height_eq_hyp_10; linarith
  have hN := hA.norm Ω F F b.1
  have hon : MatrixLinearNs1310 b.1 (C.ν 2 b) fun i => c i • q i := matrix_det_le_of_cont_lem.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  have h_step_hyp_16228 : ∀ i, q i ∈ C.X.R 2 0 := fun i => matrix_det_le_of_cont_lem.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have artin_galois_eq_lem_7136 : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_step_hyp_16228 i)
    · rw [← matrix_det_le_of_cont_lem.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← artin_galois_eq_lem_7136, finrank_span_eq_card hon.nat_deg_eq_of_lin_indep_deriv_lem, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, matrix_eq_lem_1888, h_step_hyp_45780⟩ := h_step_hyp_58786.1 b
  have h_step_hyp_15236 : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← matrix_eq_lem_1888, finrank_span_eq_card h_step_hyp_45780.nat_deg_eq_of_lin_indep_deriv_lem, Fintype.card_fin]
  subst h_step_hyp_15236
  set e := fun i => c i • q i with he
  set k := fun i => if matrixLinearDef_900 (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have core_arithmetic_exists_lem_758 : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have h_le_hyp_13218 : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, h_le_hyp_9900]
  set d := fun i => k i * (c i)⁻¹ with hd
  have core_arithmetic_exists_lem_828 : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (core_arithmetic_exists_lem_758 i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have h_step_hyp_25678 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have h_step_hyp_12326 : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_submodule_mem_hyp_10 : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (h_step_hyp_12326 i)
  have h_mem_hyp_888 : ∀ i, q' i ∈ C.X.R 2 0 := fun i => artin_galois_eq_lem_7136 ▸ h_submodule_mem_hyp_10 i
  have h_submodule_mem_hyp_50 : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [matrix_eq_lem_1888]; exact h_mem_hyp_888 i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have h_step_hyp_45490 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (core_arithmetic_exists_lem_828 i)
  have h_step_hyp_4210 : ∀ i, matrixLinearDef_900 (b.1 (d i)) = (if matrixLinearDef_900 (b.1 (c i)) = 0 then 0 else b.tensor_liouville_prop_lem_2 C.N) - matrixLinearDef_900 (b.1 (c i)) := by
    intro i
    have h_le_hyp_774 : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (core_arithmetic_exists_lem_758 i)
    show matrixLinearDef_900 (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, artin_galois_le_lem_1172 h_le_hyp_774 (inv_ne_zero (hbc i)), log_le_lem_40]
    simp only [hk]
    split_ifs
    · rw [map_one, matrix_linear_eq_zero_lem_146]; ring
    · rw [h_log_height_eq_hyp_10]; ring
  have h_le_hyp_11040 : ∀ i, 0 ≤ matrixLinearDef_900 (b.1 (d i)) := fun i => by
    rw [h_step_hyp_4210]; have h1 := matrix_det_le_of_cont_lem.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have h_step_hyp_43170 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := h_le_hyp_11040 i
    simp only [matrixLinearDef_900, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have h_eq_hyp_4374 : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨h_mem_hyp_888 i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, h_le_hyp_13218 i⟩
        rw [h_step_hyp_25678, Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, hfix, matrix_det_le_of_cont_lem.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (h_step_hyp_12326 i), hon.apply i, mul_one]
        exact h_step_hyp_43170 i
    unfold AbelianHeightsStateNs.hat expDef_2
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    MatrixLinearNs1310.submodule_mem_lem_4 (e := e) (ArtinGaloisStruct12 (C.X.R 2 0) i) (by rw [artin_galois_eq_lem_7136]; exact core_arithmetic_mem_lem_1252 _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with h_step_hyp_22732
  have hbase : ArtinGaloisStruct12 (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (core_arithmetic_exists_lem_828 j), mul_one]
  have h_le_hyp_120 : convex_measure_eq_lem_7024 Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.matrix_prod_eq_lem_10 _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < convex_measure_eq_lem_7024 Ω (C.ν 2 b) q' := by
    rw [h_le_hyp_120]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (h_step_hyp_45490 i)
  have hmono := MatrixLinearNs2360.tendsto_mono_exists_lem_4 (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) h_mem_hyp_888 fun v core_arithmetic_eq_lem_15176 => (hle b v core_arithmetic_eq_lem_15176).1
  have h_lt_hyp_1972 : 0 < convex_measure_eq_lem_7024 Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have h_val_hyp_138 : convex_measure_eq_lem_7024 Ω (C.hat 2 b) q' ≤ 1 := MatrixLinearNs2360.matrix_le_lem_246 _ q' h_eq_hyp_4374
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0).card : ℝ) * b.tensor_liouville_prop_lem_2 C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, MatrixLinearNs2360.witt_subspace_eq_of_matrix_lem_110 hN (C.ν 2 b) e q' hon h_submodule_mem_hyp_10 M, MatrixLinearNs2360.witt_subspace_eq_of_matrix_lem_110 hN (C.hat 2 b) f q' h_step_hyp_45780 h_submodule_mem_hyp_50 M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [artin_galois_le_lem_1172 hM hpos.ne', artin_galois_le_lem_1172 hM h_lt_hyp_1972.ne']
  have h1 : 0 ≤ matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.hat 2 b) q') := by
    have := log_sum_prod_ne_zero_lem h_lt_hyp_1972 h_val_hyp_138; rwa [matrix_linear_eq_zero_lem_146] at this
  have h2 : matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0).card : ℝ) * b.tensor_liouville_prop_lem_2 C.N := by
    rw [h_le_hyp_120, sum_prod_mem_lem_42 _ _ fun i _ => h_step_hyp_45490 i]
    calc ∑ i, matrixLinearDef_900 (b.1 (d i)) ≤ ∑ i, (if matrixLinearDef_900 (b.1 (c i)) = 0 then 0 else b.tensor_liouville_prop_lem_2 C.N) :=
          Finset.sum_le_sum fun i _ => by rw [h_step_hyp_4210]; linarith [(matrix_det_le_of_cont_lem.size i).1]
      _ = ∑ i ∈ univ.filter fun j => matrixLinearDef_900 (b.1 (c j)) ≠ 0, b.tensor_liouville_prop_lem_2 C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : matrixLinearDef_900 (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
