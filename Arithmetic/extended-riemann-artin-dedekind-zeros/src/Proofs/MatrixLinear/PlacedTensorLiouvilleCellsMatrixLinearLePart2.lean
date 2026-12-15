module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart6

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_linear_le_of_matrix_lem_82 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) (g : Matrix (Fin 2) (Fin 2) K) (c : ConvexMeasureNs20 M) :
    𝔟.convexMeasureDef_436 g c ≤ h_step_hyp_22880.convexMeasureDef_436 g c := by
  unfold MatrixLinearNs1896.convexMeasureDef_436 MatrixLinearNs1896.abelianHeightsDef_4
  exact iSup_mono fun j => inf_le_inf_right _ <| sup_le_sup_right
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (inf_le_inf_right _ (MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h g _))) _

private theorem matrix_linear_eq_lem_1894 {n : ℕ} (A : Fin n → M.Sub Unit) (j : Fin n) :
    (sum_eq_of_has_deriv_lem A).map (artinGaloisDef_50 K n j) = A j := by
  refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_) (matrix_linear_iff_lem_1138 fun w hw => ?_)
  · obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_of_matrix_lem_50.1 hw
    rw [matrix_eq_lem_434]; exact (matrix_linear_iff_lem_502 A x).1 hx j
  · refine matrix_linear_iff_of_matrix_lem_50.2
      ⟨Pi.single j w, (matrix_linear_iff_lem_502 A _).2 fun i => ?_, by rw [matrix_eq_lem_434, Pi.single_eq_same]⟩
    rcases eq_or_ne i j with rfl | hi
    · rw [Pi.single_eq_same]; exact hw
    · rw [Pi.single_eq_of_ne hi]; exact (A i).1.zero_mem

theorem matrix_linear_eq_of_det_lem_38 (hg : g.det ≠ 0) (c : ConvexMeasureNs20 M) (S : M.Sub Unit) : (MatrixLinearNs1896.const S).convexMeasureDef_436 g c =
    c.convexMeasureDef_810 Unit S := by
  set f : ℤ → M.Sub Unit := fun m => ((S ⊓ matrix_linear_le_lem_32 c.z m) ⊔ matrix_linear_le_lem_32 c.z (m + 1)) ⊓ matrix_linear_le_lem_32 c.z' (-m) with hf
  have hcell (j : Fin (2 * c.R + 1)) : (MatrixLinearNs1896.const S).abelianHeightsDef_4 g c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j)) =
      f (c.R - j) := by
    unfold MatrixLinearNs1896.abelianHeightsDef_4
    rw [MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 S hg, convex_measure_le_lem_648, matrix_linear_eq_lem_1894]
    simp [hf, matrix_linear_le_lem_32]
  rw [matrix_linear_prop_of_matrix_lem_80, matrix_linear_prop_lem_1554, iSup_congr hcell]
  refine le_antisymm (iSup_le fun j => le_iSup f _) (iSup_le fun m => ?_)
  by_cases hm : -(c.R : ℤ) ≤ m ∧ m ≤ c.R
  · refine le_iSup_of_le ⟨(c.R - m).toNat, by omega⟩ (le_of_eq (congrArg f ?_))
    simp; omega
  · rcases not_and_or.1 hm with hm | hm
    · simp only [hf]; rw [matrix_linear_eq_lem_12420 c.convex_measure_eq_lem_2568 (by omega)]; simp
    · simp only [hf]; rw [matrix_linear_eq_lem_12420 c.int (by omega), matrix_linear_eq_lem_12420 c.int (by omega)]; simp

section Cells
variable {c c' : ConvexMeasureNs20 M} {m : ℤ} (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m))
include hz hz'

omit hz' in
private theorem matrix_linear_eq_lem_9582 (k : ℤ) : matrix_linear_le_lem_32 c'.z k = matrix_linear_le_lem_32 c.z (k - m) := by
  simp only [matrix_linear_le_lem_32, hz, FilteredRingGrading.convex_measure_eq_zero_lem_412, Int.cast_sub]

omit hz in
private theorem matrix_linear_eq_lem_5124 (k : ℤ) : matrix_linear_le_lem_32 c'.z' k = matrix_linear_le_lem_32 c.z' (k + m) := by
  simp only [matrix_linear_le_lem_32, hz', FilteredRingGrading.convex_measure_eq_zero_lem_412, Int.cast_add, sub_neg_eq_add]

omit hz hz' in
private theorem matrix_linear_eq_lem_9684 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ}
    (h : ∀ i : ℕ, s (N - i) = s' (N' - i)) :
    coreArithmeticDef_804 s n N = coreArithmeticDef_804 s' n N' := by
  unfold coreArithmeticDef_804; congr 1; funext i; exact h i

theorem matrix_linear_eq_of_det_lem_14 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) : abs_le_lem_6 𝔟 g c' = abs_le_lem_6 𝔟 g c := by
  have key (n : ℕ) (N : ℤ) (h₀ : (c'.R : ℤ) ≤ N) (h₁ : N + c'.R < n) (h₂ : (c.R : ℤ) ≤ N - m)
      (h₃ : N - m + c.R < n) : abs_le_lem_6 𝔟 g c' = abs_le_lem_6 𝔟 g c := by
    rw [← matrix_linear_eq_lem_8474 𝔟 hg h₀ h₁, ← matrix_linear_eq_lem_8474 𝔟 hg h₂ h₃]
    have e (k : ℤ) : coreArithmeticDef_804 (matrix_linear_le_lem_32 c'.z) n k = coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (k - m) :=
      matrix_linear_eq_lem_9684 fun i => by rw [matrix_linear_eq_lem_9582 hz]; congr 1; ring
    have e₃ : prod_eq_lem_8 c' n N = prod_eq_lem_8 c n (N - m) :=
      matrix_linear_eq_lem_9684 fun i => by simp only [matrix_linear_eq_lem_9582 hz, matrix_linear_eq_lem_5124 hz']; ring_nf
    unfold lead coeffSumDef_2; rw [e, e, e₃, add_sub_right_comm]
  exact key (2 * (c'.R + c.R + m.natAbs) + 1) (c'.R + c.R + m.natAbs)
      (by omega) (by omega) (by omega) (by omega)

theorem matrix_linear_eq_lem_7484 (S : M.Sub Unit) : (swap c').convexMeasureDef_810 Unit S = (swap c).convexMeasureDef_810 Unit S := by
  rw [matrix_linear_prop_lem_1554, matrix_linear_prop_lem_1554]
  refine ((Equiv.addRight m).iSup_congr fun k => ?_)
  simp only [swap, Equiv.coe_addRight, matrix_linear_eq_lem_9582 hz, matrix_linear_eq_lem_5124 hz']
  ring_nf

theorem det_ne_zero_lem_150 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) : 𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c := by
  rw [matrix_linear_eq_of_matrix_lem_126, matrix_linear_eq_of_matrix_lem_126, matrix_linear_eq_of_det_lem_14 hz hz' hg, matrix_linear_eq_lem_7484 hz hz']
end Cells

theorem matrix_linear_eq_of_det_lem_62 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c c' : ConvexMeasureNs20 M} (hz : c'.z = c.z)
    (hz' : c'.z' = c.z') :
    𝔟.convexMeasureDef_436 g c' = 𝔟.convexMeasureDef_436 g c :=
  det_ne_zero_lem_150 (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem convex_measure_eq_lem_6418 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {c : ConvexMeasureNs20 M} (hz : c.z = 0) : 𝔟.convexMeasureDef_436 g c =
    𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
  obtain ⟨c₀, h₁, h₂, h₃⟩ : ∃ c₀ : ConvexMeasureNs20 M, c₀.z = c.z ∧ c₀.z' = c.z' ∧ c₀.R = 0 :=
    ⟨⟨c.z, c.z', 0, c.matrix_linear_eq_lem_3368, by rw [hz]; exact ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩, rfl, rfl, rfl⟩
  rw [matrix_linear_eq_of_det_lem_62 hg 𝔟 (c := c₀) (c' := c) h₁.symm h₂.symm]
  obtain ⟨z, z', R, h_eq_hyp_3362, hi⟩ := c₀
  have hi' := ConvexMeasureNs20.convex_measure_eq_lem_2568 ⟨z, z', R, h_eq_hyp_3362, hi⟩
  simp only at h₃ hi'; subst h₃
  have t₀' : z'.step 0 = ⊤ := by simpa using hi'.2.1
  have e₀ := matrix_eq_lem_434 (M := M) (0 : Fin 1)
  simp only [Fin.val_zero] at e₀
  have hcell : 𝔟.abelianHeightsDef_4 g z 0 0 = 𝔟.convex_measure_eq_lem_120 (matrixMatrixDef_62 g) := by
    rw [← MatrixLinearNs1896.convex_measure_le_lem_962 𝔟 hg]
    refine le_antisymm (matrix_linear_iff_lem_1138 fun w hw => ?_) (matrix_linear_iff_lem_1138 fun w hw => ?_)
    · obtain ⟨x, hx, -, hw⟩ := (matrix_linear_iff_lem_748 (j := ⟨0, by omega⟩)).1 hw
      rw [matrix_linear_eq_lem_12420 hi (by simp), matrix_iff_lem_126, sub_eq_zero] at hw
      exact matrix_linear_iff_of_matrix_lem_50.2 ⟨x, hx, by rw [e₀]; exact hw.symm⟩
    · obtain ⟨x, hx, rfl⟩ := matrix_linear_iff_of_matrix_lem_50.1 hw
      refine (matrix_linear_iff_lem_748 (j := ⟨0, by omega⟩)).2 ⟨x, hx, fun i => ?_, ?_⟩
      · rw [matrix_linear_lt_lem_64 hi (by simp)]; exact matrix_linear_iff_lem_564 _
      · rw [matrix_linear_eq_lem_12420 hi (by simp), matrix_iff_lem_126, e₀]; exact sub_self _
  unfold MatrixLinearNs1896.convexMeasureDef_436; dsimp only
  refine le_antisymm (iSup_le fun ⟨j, hj⟩ => ?_) (le_iSup_of_le ⟨0, by omega⟩ ?_)
  · obtain rfl : j = 0 := by omega
    simp [t₀', hcell]
  · simp [t₀', hcell]

section CoreArithmeticNs3920
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem matrix_linear_le_lem_1126 (h : ∀ k < i, y k ∈ U) : arithmeticAction M.W T y i - T i i • y i ∈ U := by
  rw [matrix_sum_iff_lem_12, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hk | hk
  · exact U.smul_mem _ (h k hk)
  · rw [hT i k hk, zero_smul]; exact U.zero_mem

private theorem matrix_coeff_eq_zero_lem (h : ∀ k ≤ i, y k ∈ U) : arithmeticAction M.W T y i ∈ U := by
  simpa using U.add_mem (matrix_linear_le_lem_1126 hT fun k hk => h k hk.le) (U.smul_mem (T i i) (h i le_rfl))
end CoreArithmeticNs3920

private theorem coeff_le_of_matrix_lem {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    matrixDef_736 τ e i k = if (k : ℕ) ≤
        i then τ 0 0 ^ (k : ℕ) * (matrixMatrixDef_274 τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  have hl : matrixMatrixDef_274 τ 0 = C (τ 0 0) * X := by simp [matrixMatrixDef_274, h]
  simp only [matrixDef_736, hl, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private theorem matrix_linear_le_of_matrix_det_lem_30 {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0)
    (hg : g.det ≠ 0)
    (𝔟 : MatrixLinearNs1896 M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.abelianHeightsDef_4 (τ * g) z R j ≤ 𝔟.abelianHeightsDef_4 g z R j :=
        by
  have h_le_hyp_15172 : (τ * g).det ≠ 0 := by simp [hτ, hg]
  simp [Matrix.det_fin_two, h] at hτ
  conv_lhs => unfold MatrixLinearNs1896.abelianHeightsDef_4
  refine sup_le ?_ le_sup_right
  have hmono := MatrixLinearNs1896.mono_eq_lem_88 𝔟 h_le_hyp_15172 (2 * R + 1)
  rw [MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10, inf_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 hmono.directed_le, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun e => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _
      (inf_le_inf_left _ (hmono (Nat.le_add_right e (2 * R + 1))))).trans ?_
  have hE : 2 * R + 1 ≤ e + (2 * R + 1) := Nat.le_add_left _ _
  refine matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨x, ⟨hxD, a, ha, rfl⟩, rfl⟩ := matrix_linear_iff_of_matrix_lem_50.1 hw
  set T := matrixDef_736 τ (e + (2 * R + 1)) with h_step_hyp_58650
  replace ha : arithmeticAction M.W (matrixDef_736 g _) (arithmeticAction M.W T a) ∈ (𝔟.b _).1 := by rwa [core_arithmetic_eq_lem_6568, ← polynomial_rings_eq_of_matrix_lem_104]
  have hT : ∀ i k, i < k → T i k = 0 :=
      fun i k hik => by simp [h_step_hyp_58650, coeff_le_of_matrix_lem h, not_le.2 hik]
  set J : Fin (e + (2 * R + 1)) := Fin.castLE hE j
  set c := T J J with h_step_hyp_13634
  have hc : c ≠ 0 := by
    simp [h_step_hyp_13634, h_step_hyp_58650, coeff_le_of_matrix_lem h, coeff_zero_eq_eval_zero, matrixMatrixDef_274, hτ]
  have hx : ∀ i : Fin (2 * R + 1), arithmeticAction M.W (trunc K _ _) a i = a (Fin.castLE hE i) :=
      fun i => by rw [matrix_linear_eq_lem_8420 hE]
  have h_step_hyp_41392 : ∀ i :
      Fin (2 * R + 1), a (Fin.castLE hE i) ∈ (z.step (R - i + if (i : ℕ) < j then 1 else 0)).linearRecurrenceDef :=
    fun i => by rw [← hx]; exact (matrix_linear_iff_lem_502 _ _).1 hxD i
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ k i : ℕ, k ≤ i → (R - i + if i < (j : ℕ) then 1 else 0 : ℝ) ≤ R - k + if k <
      (j : ℕ) then 1 else 0 := by
    intro k i hki; have : (k : ℝ) ≤ i := Nat.cast_le.2 hki
    split_ifs <;> linarith
  have hA : ∀ i : Fin (2 * R + 1), arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a) i ∈
      (z.step (R - i + if (i : ℕ) < j then 1 else 0)).linearRecurrenceDef := fun i => by
    rw [matrix_linear_eq_lem_8420 hE]; beta_reduce
    refine matrix_coeff_eq_zero_lem hT fun k hk => ?_
    exact matrix_linear_le_lem_818 (z.anti (core_arithmetic_eq_of_matrix_lem_476 k i hk)) (h_step_hyp_41392 ⟨k, lt_of_le_of_lt hk i.2⟩)
  have hB : arithmeticAction M.W T a J - c • a J ∈ (z.step (R - j + 1)).linearRecurrenceDef := by
    refine matrix_linear_le_lem_1126 hT fun k hk => ?_
    have hk' : (k : ℕ) < j := hk
    have := h_step_hyp_41392 ⟨k, by have := j.2; omega⟩
    simp only [hk', ↓reduceIte] at this
    exact matrix_linear_le_lem_818 (z.anti (by have : (k : ℝ) < j := Nat.cast_lt.2 hk'; linarith)) this
  have hy : arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1)).1 := by
    rw [MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10]
    exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (le_iSup (fun e' => ((𝔟.b e').tensorLiouvilleDef_10 (matrixDef_736 g e')).map (trunc K _ e'))
      (e + (2 * R + 1))) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ha, rfl⟩)
  unfold MatrixLinearNs1896.abelianHeightsDef_4
  rw [matrix_eq_lem_434, hx]
  refine matrix_linear_iff_lem_932.2 ⟨arithmeticAction M.W (artinGaloisDef_50 K _ j) (c⁻¹ • arithmeticAction M.W (trunc K _ _) (arithmeticAction M.W T a)) (),
    matrix_linear_iff_of_matrix_lem_50.2 ⟨_,
        ⟨Submodule.smul_mem _ _ hy, (matrix_linear_iff_lem_502 _ _).2 fun i => Submodule.smul_mem _ c⁻¹ (hA i)⟩,
            rfl⟩, ?_⟩
  rw [matrix_eq_lem_434, Pi.smul_apply, matrix_linear_eq_lem_8420 hE]
  convert Submodule.smul_mem _ (-c⁻¹) hB using 1
  simp [smul_sub, smul_smul, hc]
  abel

theorem matrix_linear_eq_of_matrix_det_lem_68 (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) : 𝔟.convexMeasureDef_436 g' c = 𝔟.convexMeasureDef_436 g c := by
  have det_eq_lem_342 {u v : Matrix (Fin 2) (Fin 2) K} {b : K} (hu : u.det ≠ 0) (core_arithmetic_eq_lem_15176 : v.det ≠ 0)
      (hvu : v 0 = b • u 0)
      (j : Fin (2 * c.R + 1)) : 𝔟.abelianHeightsDef_4 v c.z c.R j ≤ 𝔟.abelianHeightsDef_4 u c.z c.R j := by
    have hu' := hu.isUnit
    have e : v * u⁻¹ * u = v := Matrix.nonsing_inv_mul_cancel_right _ _ hu'
    have matrix_linear_le_lem_662 : (v * u⁻¹) 0 1 = 0 := by
      have abs_sum_le_lem_246 : ∀ k, v 0 k = b * u 0 k := fun k => by rw [hvu]; rfl
      rw [Matrix.mul_apply]
      simp_rw [abs_sum_le_lem_246, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu']
      simp
    have diff_det_eq_of_matrix_lem_6 : (v * u⁻¹).det ≠ 0 := left_ne_zero_of_mul (b := u.det) (by rwa [← Matrix.det_mul, e])
    simpa [e] using matrix_linear_le_of_matrix_det_lem_30 matrix_linear_le_lem_662 diff_det_eq_of_matrix_lem_6 hu 𝔟 c.z j
  have ha : a ≠ 0 := by
    rintro rfl; apply hg'
    simp [Matrix.det_fin_two, congrFun h 0, congrFun h 1]
  have h' : g 0 = a⁻¹ • g' 0 := by simp [h, smul_smul, ha]
  unfold MatrixLinearNs1896.convexMeasureDef_436
  exact iSup_congr fun j => congrArg (· ⊓ _) (le_antisymm (det_eq_lem_342 hg hg' h j) (det_eq_lem_342 hg' hg h' j))

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
