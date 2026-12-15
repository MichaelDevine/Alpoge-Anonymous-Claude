module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup ModularForm Complex
open scoped MatrixGroups ModularForm Manifold

private noncomputable def matrixLinearDef_282 (F : ℍ → ℂ) (h : ℕ) (j : ℤ) : ℍ → ℂ :=
  fun τ ↦ F (((j : ℝ) / h) +ᵥ τ)

private lemma matrix_linear_eq_lem_5302 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (τ : ℍ) : f (g • τ) = f τ * denom g τ ^ 2 := by
  have h1 : (⇑f ∣[(2 : ℤ)] g) = ⇑f := by
    rw [SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hg)
  have h2 := congrFun h1 τ
  rw [SL_slash_apply] at h2
  have h3 : denom g τ ≠ 0 := denom_ne_zero _ _
  rw [← h2, mul_assoc, ← zpow_natCast, ← zpow_add₀ h3]
  simp

private lemma matrix_linear_eq_of_zmod_lem_90 {M h : ℕ} [NeZero h] (f : CuspForm (Gamma0 M) 2) {j j' : ℤ}
    (hj : (j : ZMod h) = j') : matrixLinearDef_282 f h j = matrixLinearDef_282 f h j' := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hj
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hT : ModularGroup.T ^ t ∈ Gamma0 M := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  funext τ
  have key : ((j' : ℝ) / h) +ᵥ τ = ModularGroup.T ^ t • (((j : ℝ) / h) +ᵥ τ) := by
    rw [modular_T_zpow_smul, vadd_vadd]
    congr 1
    have : (j' : ℝ) = j + h * t := by exact_mod_cast (by linarith [ht] : j' = j + h * t)
    rw [this]
    field_simp
    ring
  simp only [matrixLinearDef_282]
  rw [key, matrix_linear_eq_lem_5302 f hT, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
  simp

private lemma matrix_linear_dvd_lem_36 {M h m : ℕ} (hM : M = h ^ 2 * m) (hh : h ≠ 0)
    (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) (j : ℤ) :
    matrixLinearDef_282 f h j ∣[(2 : ℤ)] g = matrixLinearDef_282 f h (j * g 1 1 ^ 2) := by
  obtain ⟨c₀, hc⟩ : (M : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  rw [hM] at hc
  push_cast at hc
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [hc] at diff_det_eq_of_matrix_lem_6
  let g' : SL(2, ℤ) := ⟨!![g 0 0 + h * m * c₀ * j,
    g 0 1 - g 1 1 * j * g 0 1 * h * m * c₀ - m * c₀ * j * (j * g 1 1 ^ 2);
    h ^ 2 * m * c₀, g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)], by
      rw [Matrix.det_fin_two_of]
      linear_combination (1 - h * m * c₀ * j * g 1 1) * diff_det_eq_of_matrix_lem_6⟩
  have hg' : g' ∈ Gamma0 M := by
    rw [Gamma0_mem]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hM]
    push_cast
    rw [show ((h : ZMod (h ^ 2 * m)) ^ 2 * m * c₀) = ((h ^ 2 * m : ℕ) : ZMod (h ^ 2 * m)) * c₀ by
      push_cast; ring, ZMod.natCast_self, zero_mul]
  funext τ
  have h_ne_zero_hyp_296 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : denom g τ ≠ 0 := denom_ne_zero _ _
  have h_det_eq_hyp_12 : ((g 0 0 : ℤ) : ℂ) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (h ^ 2 * m * c₀) = 1 := by
    exact_mod_cast diff_det_eq_of_matrix_lem_6
  have h_eq_zero_hyp_128 : ((g 1 0 : ℤ) : ℂ) = h ^ 2 * m * c₀ := by exact_mod_cast hc
  have matrix_linear_exists_lem_288 : ((j : ℝ) / h) +ᵥ (g • τ) = g' • ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_vadd]
    rw [ModularGroup.denom_apply] at hD
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
      eq_intCast] at hD ⊢
    push_cast at hD ⊢
    rw [h_eq_zero_hyp_128] at hD ⊢
    have hD' : (h : ℂ) ^ 2 * m * c₀ * ((j * g 1 1 ^ 2 : ℂ) / h + τ) +
        (g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)) = h ^ 2 * m * c₀ * τ + g 1 1 := by
      field_simp
      ring
    rw [hD', eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    field_simp
    linear_combination (-(j : ℂ) * (g 1 1 : ℤ)) * h_det_eq_hyp_12
  have hden : denom g' ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) = denom g τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_vadd]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rw [h_eq_zero_hyp_128]
    field_simp
    ring
  rw [SL_slash_apply]
  simp only [matrixLinearDef_282]
  rw [matrix_linear_exists_lem_288, matrix_linear_eq_lem_5302 f hg', hden, mul_assoc, ← zpow_natCast, ← zpow_add₀ hD]
  simp

private lemma zmod_mem_lem_40 (h : ℕ) [NeZero h] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod h) = cexp (2 * Real.pi * Complex.I * n / h) := by
  simpa using ZMod.stdAddChar_coe (N := h) (n : ℤ)

private lemma zmod_eq_lem_302 (s : ℝ) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 ((s +ᵥ τ : ℍ) : ℂ) ^ n =
      cexp (2 * Real.pi * Complex.I * n * s) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
  simp only [Function.Periodic.qParam, coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmod_eq_lem_230 (a : ℕ → ℤ) (h : ℕ) [NeZero h] (x : ZMod h) (τ : ℍ) :
    sumZmodZmodDef_30 a h x (((1 : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x * sumZmodZmodDef_30 a h x τ := by
  simp only [sumZmodZmodDef_30]
  rw [← tsum_mul_left]
  congr 1
  funext n
  split_ifs with hn
  · rw [zmod_eq_lem_302, ← hn, zmod_mem_lem_40]
    push_cast
    ring_nf
  · simp

private lemma zmod_prop_of_sum_lem_2 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2) (hf : CoreArithmeticNs2810 f a) (x : ZMod h) :
    sumZmodZmodDef_30 a h x = fun τ ↦ (h : ℂ)⁻¹ *
      ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) * matrixLinearDef_282 f h (i.val : ℤ) τ := by
  have : NeZero M := ⟨by omega⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (f τ) := by
    intro τ
    have := ModularForm.hasSum_qExpansion (h := 1) f one_pos (by simp) τ
    simpa [hf _] using this
  have hshift : ∀ (τ : ℍ) (i : ZMod h), HasSum (fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i))
      (matrixLinearDef_282 f h (i.val : ℤ) τ) := by
    intro τ i
    convert hsum ((((i.val : ℤ) : ℝ) / h) +ᵥ τ) using 1
    swap
    · rfl
    funext n
    have hc : ZMod.stdAddChar ((n : ZMod h) * i) =
        cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) := by
      rw [← zmod_mem_lem_40]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [zmod_eq_lem_302, hc]
    have he : cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) =
        cexp (2 * Real.pi * Complex.I * n * ((((i.val : ℤ) : ℝ) / h : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [he]
    ring
  funext τ
  have h_le_hyp_7034 := (hasSum_sum (fun i (_ : i ∈ Finset.univ) ↦
    (hshift τ i).mul_left (ZMod.stdAddChar (-(x * i))))).mul_left (h : ℂ)⁻¹
  simp only [sumZmodZmodDef_30]
  refine HasSum.tsum_eq ?_
  convert h_le_hyp_7034 using 1
  funext n
  have hchar : ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i)) =
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n *
        ∑ i : ZMod h, ZMod.stdAddChar (i * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring_nf
  rw [hchar, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma zmod_dvd_lem_16 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 2 ∣ M)
    (hf : IsWittSubspaceExistsPred156 a M) (x : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] g = sumZmodZmodDef_30 a h ((g 0 0 : ZMod h) ^ 2 * x) := by
  obtain ⟨f, matrix_eq_lem_2288⟩ := hf
  obtain ⟨m, hm⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have matrix_det_le_of_cont_lem : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans ⟨h * m, by push_cast [hm]; ring⟩ h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [diff_det_eq_of_matrix_lem_6]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  have key : ∀ j : ℤ, ∀ τ : ℍ, matrixLinearDef_282 f h j (g • τ) * denom g τ ^ (-(2 : ℤ)) =
      matrixLinearDef_282 f h (j * g 1 1 ^ 2) τ := by
    intro j τ
    have := congrFun (matrix_linear_dvd_lem_36 hm hh f hg j) τ
    rwa [SL_slash_apply] at this
  funext τ
  rw [SL_slash_apply, zmod_prop_of_sum_lem_2 hM1 f matrix_eq_lem_2288, zmod_prop_of_sum_lem_2 hM1 f matrix_eq_lem_2288]
  simp only [Finset.mul_sum, Finset.sum_mul]
  let D : (ZMod h)ˣ := ⟨(g 1 1 : ZMod h) ^ 2, (g 0 0 : ZMod h) ^ 2,
    by rw [← mul_pow, mul_comm, matrix_det_le_of_cont_lem, one_pow], by rw [← mul_pow, matrix_det_le_of_cont_lem, one_pow]⟩
  refine Fintype.sum_equiv (Units.mulRight D) _ _ (fun i ↦ ?_)
  rw [mul_assoc, mul_assoc, key, matrix_linear_eq_of_zmod_lem_90 f (j' := ((i * (g 1 1 : ZMod h) ^ 2).val : ℤ))
    (by simp)]
  simp only [Units.mulRight_apply, D]
  congr 3
  linear_combination (x * i * ((g 0 0 : ZMod h) * (g 1 1 : ZMod h) + 1)) * matrix_det_le_of_cont_lem

private lemma matrix_linear_eq_lem_4382 (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

private lemma matrix_linear_ne_zero_lem_804 (g : SL(2, ℤ)) (z : ℂ) : denom g z = (g 1 0 : ℂ) * z + g 1 1 := by
  simp [denom]

private lemma matrix_linear_eq_lem_5912 (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0)
    (hE : K * H ^ 2 * m * (z + 1 / H) + 1 ≠ 0) :
    (z + 1 / H) / (K * H ^ 2 * m * (z + 1 / H) + 1) =
      1 / H + ((1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + -(K * m)) /
        (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) := by
  have hW : -(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m) =
      (K * H ^ 2 * m * (z + 1 / H) + 1) / (K * H ^ 2 * m * z + 1) := by
    field_simp
    ring
  rw [hW, div_div_eq_mul_div, add_mul, mul_assoc (1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2),
    div_mul_cancel₀ z hD,
    div_add_div _ _ hH hE, div_eq_div_iff hE (mul_ne_zero hH hE)]
  field_simp
  ring

private lemma matrix_linear_eq_lem_12244 (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0) :
    K * H ^ 2 * m * (z + 1 / H) + 1 =
      (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) *
        (K * H ^ 2 * m * z + 1) := by
  field_simp
  ring

private lemma matrix_eq_lem_2588 (N : ℕ) :
    (matrixDetDef_74 N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma matrix_abs_exists_lem_8 (N k : ℕ) : matrixDetDef_74 N ^ k = matrixDetDef_74 (k * N) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matrix_eq_lem_2588]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix_eq_lem_2588, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
    ring

private lemma zmod_mem_lem_4 {M h : ℕ} [NeZero h] (hM : h ^ 3 ∣ M) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (k : ZMod h) :
    matrixDetDef_74 (M / h) ^ k.val * g *
        (matrixDetDef_74 (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹ ∈ Gamma0 M ∧
      (((matrixDetDef_74 (M / h) ^ k.val * g *
        (matrixDetDef_74 (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹) 0 0 : ℤ) : ZMod h) =
        (g 0 0 : ZMod h) := by
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN]
  set k' := ((g 0 0 : ZMod h) ^ 2 * k).val with hk'
  have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c₀, hc⟩ : ((h ^ 3 * m : ℕ) : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have h0 : ((h : ℕ) : ZMod h) = 0 := ZMod.natCast_self h
  have hd : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [diff_det_eq_of_matrix_lem_6]; simp
    rw [hc] at this
    push_cast at this
    simpa [h0] using this
  have h_eq_hyp_322 : ((h : ℕ) : ℤ) ∣ (k.val : ℤ) * g 0 0 - (k' : ℤ) * g 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination (-(k * (g 0 0 : ZMod h))) * hd
  obtain ⟨e, he⟩ := h_eq_hyp_322
  simp only [matrix_abs_exists_lem_8, Gamma0_mem]
  constructor
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨e + c₀ - k.val * k' * h * m * g 0 1, ?_⟩
    simp [matrix_eq_lem_2588, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
    simp only [ZMod.natCast_val] at he
    push_cast at hc
    linear_combination ((h : ℤ) ^ 2 * m) * he + hc
  · simp [matrix_eq_lem_2588, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]

private def IsMatrixDetZmodLePred (h m k : ℤ) : SL(2, ℤ) :=
  ⟨!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m); -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m],
    by simp [Matrix.det_fin_two]; ring⟩

private lemma zmod_dvd_lem {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : IsWittSubspaceExistsPred156 a M) (x : ZMod h) (k : ℕ) (τ : ℍ) :
    (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k)) (((1 : ℝ) / h) +ᵥ τ) =
      ZMod.stdAddChar x * (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k)) τ := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN, matrix_abs_exists_lem_8]
  set γ := matrixDetDef_74 (k * (h ^ 2 * m)) with hγ
  set w := IsMatrixDetZmodLePred h m k with hw
  have h_mem_hyp_3364 : w ∈ Gamma0 (h ^ 3 * m) := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-((k : ℤ) ^ 2 * m), by simp [w, IsMatrixDetZmodLePred]; ring⟩
  have hw0 : ((w 0 0 : ℤ) : ZMod h) = 1 := by
    simp [w, IsMatrixDetZmodLePred]
  have h_weighted_homog_hyp_12 : ∀ y : ℍ, sumZmodZmodDef_30 a h x (w • y) = sumZmodZmodDef_30 a h x y * denom w y ^ 2 := by
    intro y
    have := congrFun (zmod_dvd_lem_16 hM1 hM2 hf x h_mem_hyp_3364) y
    rw [hw0, one_pow, one_mul, SL_slash_apply] at this
    have hd := denom_ne_zero w y
    rw [← this, mul_assoc, ← zpow_natCast, ← zpow_add₀ hd]
    norm_num
  have hγ' : ∀ i j, (γ i j : ℂ) = ((!![1, 0; ((k * (h ^ 2 * m) : ℕ) : ℤ), 1] :
      Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) := fun i j ↦ by rw [hγ, matrix_eq_lem_2588]
  have hw' : ∀ i j, (w i j : ℂ) = ((!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m);
      -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) :=
    fun i j ↦ rfl
  have hH : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : (k : ℂ) * h ^ 2 * m * τ + 1 ≠ 0 := by
    have := denom_ne_zero γ τ
    rw [matrix_linear_ne_zero_lem_804, hγ', hγ'] at this
    simpa [mul_assoc] using this
  have hE : (k : ℂ) * h ^ 2 * m * ((τ : ℂ) + 1 / h) + 1 ≠ 0 := by
    have := denom_ne_zero γ (((1 : ℝ) / h) +ᵥ τ)
    rw [matrix_linear_ne_zero_lem_804, hγ', hγ', coe_vadd] at this
    simpa [mul_assoc, add_comm] using this
  have hden : denom γ (((1 : ℝ) / h) +ᵥ τ) = denom w ((γ • τ : ℍ) : ℂ) * denom γ τ := by
    rw [matrix_linear_ne_zero_lem_804, matrix_linear_ne_zero_lem_804, matrix_linear_ne_zero_lem_804, matrix_linear_eq_lem_4382, coe_vadd]
    simp only [hγ', hw']
    have := matrix_linear_eq_lem_12244 k h m τ hH hD
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at this ⊢
    push_cast at this ⊢
    linear_combination this
  have matrix_linear_exists_lem_288 : γ • (((1 : ℝ) / h) +ᵥ τ) = ((1 : ℝ) / h) +ᵥ (w • (γ • τ)) := by
    apply UpperHalfPlane.ext
    rw [matrix_linear_eq_lem_4382, coe_vadd, coe_vadd, matrix_linear_eq_lem_4382, matrix_linear_eq_lem_4382]
    simp only [hγ', hw', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    have := matrix_linear_eq_lem_5912 k h m τ hH hD hE
    linear_combination this
  rw [SL_slash_apply, SL_slash_apply, matrix_linear_exists_lem_288, zmod_eq_lem_230, h_weighted_homog_hyp_12, hden]
  have h1 := denom_ne_zero γ τ
  have h2 := denom_ne_zero w (γ • τ)
  simp only [zpow_neg, zpow_two, mul_inv]
  field_simp

private def IsMatrixLinearDvdPred4 (φ : ℍ → ℂ) : Prop :=
  MDiff φ ∧ ∀ g : SL(2, ℤ), IsZeroAtImInfty (φ ∣[(2 : ℤ)] g)

private lemma matrix_linear_dvd_lem_82 {M : ℕ} [NeZero M] (f : CuspForm (Gamma1 M) 2)
    (γ : SL(2, ℤ)) : IsMatrixLinearDvdPred4 (⇑f ∣[(2 : ℤ)] γ) := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [← CuspForm.coe_translate]
    exact ModularFormClass.holo _
  · rw [← SlashAction.slash_mul]
    exact CuspFormClass.zero_at_infty_slash f _

private lemma sum_mem_lem_212 {ι : Type*} (s : Finset ι) (φ : ι → ℍ → ℂ)
    (hφ : ∀ i ∈ s, IsMatrixLinearDvdPred4 (φ i)) : IsMatrixLinearDvdPred4 (∑ i ∈ s, φ i) := by
  refine Finset.sum_induction φ IsMatrixLinearDvdPred4 (fun u v hu core_arithmetic_eq_lem_15176 ↦ ⟨hu.1.add core_arithmetic_eq_lem_15176.1, fun g ↦ ?_⟩)
    ⟨?_, fun g ↦ ?_⟩ hφ
  · rw [SlashAction.add_slash]
    exact (hu.2 g).add (core_arithmetic_eq_lem_15176.2 g)
  · exact mdifferentiable_const
  · rw [SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _

private lemma matrix_linear_prop_lem_1794 {φ : ℍ → ℂ} (c : ℂ) (hφ : IsMatrixLinearDvdPred4 φ) :
    IsMatrixLinearDvdPred4 (c • φ) :=
  ⟨hφ.1.const_smul c, fun g ↦ by rw [SL_smul_slash]; exact (hφ.2 g).smul c⟩

private lemma coeff_eq_zero_of_zmod_lem {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : IsZmodExistsPred2) (hf : IsWittSubspaceExistsPred156 a M) (x : ZMod h) (k n : ℕ)
    (hn : (n : ZMod h) ≠ x) :
    (qExpansion 1 (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k))).coeff n = 0 := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  set G := sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k) with hG
  have h_le_hyp_1668 : IsMatrixLinearDvdPred4 G := by rw [hG, ← hg]; exact matrix_linear_dvd_lem_82 g _
  have h_step_hyp_59684 : MDiff G := h_le_hyp_1668.1
  have hbdd : IsBoundedAtImInfty G := by
    have := h_le_hyp_1668.2 1
    rw [SlashAction.slash_one] at this
    exact this.boundedAtFilter
  have core_arithmetic_exists_lem_630 : ∀ (j : ℕ) (τ : ℍ),
      G (((j : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x ^ j * G τ := by
    intro j
    induction j with
    | zero => intro τ; simp
    | succ j ih =>
      intro τ
      have e : (((j + 1 : ℕ) : ℝ) / h) +ᵥ τ = ((1 : ℝ) / h) +ᵥ (((j : ℝ) / h) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1; push_cast; ring
      rw [e, hG, zmod_dvd_lem hM1 hM hf x k, ← hG, ih, pow_succ]; ring
  have infPlaceFinPlaceDiscrDef : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hper : Function.Periodic (G ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have := core_arithmetic_exists_lem_630 h τ
    rw [div_self infPlaceFinPlaceDiscrDef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul] at this
    exact this
  have hsum := fun τ : ℍ ↦ hasSum_qExpansion (f := G) one_pos hper h_step_hyp_59684 hbdd τ
  set c := fun m : ℕ ↦ (qExpansion 1 G).coeff m
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 (((1 : ℝ) / h +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ * ZMod.stdAddChar (1 : ZMod h) := by
    intro τ
    have := ZMod.stdAddChar_coe (N := h) 1
    push_cast at this
    rw [this, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add,
      UpperHalfPlane.coe_vadd]
    congr 1
    push_cast
    ring
  have hsum' : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (ZMod.stdAddChar (-x) * ZMod.stdAddChar (m : ZMod h) *
      c m) • Function.Periodic.qParam 1 τ ^ m) (G τ) := by
    intro τ
    have h1 := (hsum ((1 : ℝ) / h +ᵥ τ)).mul_left (ZMod.stdAddChar (-x))
    have h2 : ZMod.stdAddChar (-x) * G ((1 : ℝ) / h +ᵥ τ) = G τ := by
      have := core_arithmetic_exists_lem_630 1 τ
      rw [Nat.cast_one, pow_one] at this
      rw [this, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
        one_mul]
    rw [h2] at h1
    convert h1 using 2 with m
    rw [hq, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, smul_eq_mul,
      smul_eq_mul]
    ring
  have h_step_hyp_19638 := analyticAt_cuspFunction_zero one_pos hper h_step_hyp_59684 hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos h_step_hyp_19638 hsum').hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos h_step_hyp_19638 hsum).hasFPowerSeriesAt
  have huniq : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) * c n = c n := by
    simpa using congr_arg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)
  have coeff_ne_zero_of_val_lem : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) ≠ 1 := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := h)),
      Ne, ZMod.injective_stdAddChar.eq_iff]
    intro h0
    exact hn (by linear_combination h0)
  have : (ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) - 1) * c n = 0 := by
    rw [sub_mul, one_mul, huniq, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)

private lemma matrix_linear_prop_of_zmod_lem_6 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : IsZmodExistsPred2) (hf : IsWittSubspaceExistsPred156 a M) (t : ZMod h) :
    IsMatrixLinearDvdPred4 (sumZmodZmodDef_8 a M h t) := by
  have : NeZero M := ⟨by omega⟩
  unfold sumZmodZmodDef_8
  refine sum_mem_lem_212 _ _ fun x _ ↦ sum_mem_lem_212 _ _ fun k _ ↦
    matrix_linear_prop_lem_1794 _ ?_
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  rw [← hg]
  exact matrix_linear_dvd_lem_82 g _

private lemma matrix_linear_dvd_of_zmod_lem {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : IsWittSubspaceExistsPred156 a M) (t : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    sumZmodZmodDef_8 a M h t ∣[(2 : ℤ)] g = sumZmodZmodDef_8 a M h t := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  have matrix_det_le_of_cont_lem : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have diff_det_eq_of_matrix_lem_6 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_pow_self h (by norm_num)) hM)) h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [diff_det_eq_of_matrix_lem_6]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  set A : (ZMod h)ˣ := ⟨(g 0 0 : ZMod h) ^ 2, (g 1 1 : ZMod h) ^ 2,
    by rw [← mul_pow, matrix_det_le_of_cont_lem, one_pow], by rw [← mul_pow, mul_comm, matrix_det_le_of_cont_lem, one_pow]⟩ with hA
  have term : ∀ (x : (ZMod h)ˣ) (k : ZMod h),
      (sumZmodZmodDef_30 a h x ∣[(2 : ℤ)] (matrixDetDef_74 (M / h) ^ k.val)) ∣[(2 : ℤ)] g =
        sumZmodZmodDef_30 a h ((A * x : (ZMod h)ˣ) : ZMod h) ∣[(2 : ℤ)]
          (matrixDetDef_74 (M / h) ^ (((A : ZMod h) * k).val)) := by
    intro x k
    obtain ⟨hmem, h_step_hyp_49946⟩ := zmod_mem_lem_4 hM hg k
    set v := matrixDetDef_74 (M / h)
    set mvpoly_poly_eq_zero_of_prime_val_lem := v ^ k.val * g * (v ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹
    have mvpoly_poly_tot_deg_le_lem_206 : v ^ k.val * g = mvpoly_poly_eq_zero_of_prime_val_lem * v ^ (((g 0 0 : ZMod h) ^ 2 * k).val) := by
      simp [mvpoly_poly_eq_zero_of_prime_val_lem]
    rw [← SlashAction.slash_mul, mvpoly_poly_tot_deg_le_lem_206, SlashAction.slash_mul,
      zmod_dvd_lem_16 hM1 hM2 hf _ hmem, h_step_hyp_49946]
    simp [hA]
  unfold sumZmodZmodDef_8
  simp only [SlashAction.sum_slash, SL_smul_slash, term]
  refine Fintype.sum_equiv (Equiv.mulLeft A) _ _ (fun x ↦ ?_)
  refine Fintype.sum_equiv (Units.mulLeft A) _ _ (fun k ↦ ?_)
  simp only [Equiv.coe_mulLeft, Units.mulLeft_apply]
  congr 3
  simp only [mul_inv_rev, Units.val_mul]
  rw [mul_comm (A : ZMod h) k]
  have : ((A⁻¹ : (ZMod h)ˣ) : ZMod h) * (A : ZMod h) = 1 := by simp
  have h_ne_zero_hyp_1368 : (A : ZMod h) = (g 0 0 : ZMod h) ^ 2 := rfl
  rw [h_ne_zero_hyp_1368] at this
  linear_combination (t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) * this

theorem matrix_linear_eq_lem_13056 : IsWittSubspaceEqPred1160 := by
  intro hres a M h _ hM1 hM hf
  refine ⟨fun x k n hn ↦ coeff_eq_zero_of_zmod_lem hM1 hM hres hf x k n hn, fun t ↦ ?_⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨artin_galois_prop_lem_1672, witt_subspace_eq_zero_lem_174⟩ := matrix_linear_prop_of_zmod_lem_6 hM1 hM hres hf t
  refine ⟨⟨⟨sumZmodZmodDef_8 a M h t, ?_⟩, artin_galois_prop_lem_1672, ?_⟩, rfl⟩
  · intro γ hγ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
    exact matrix_linear_dvd_of_zmod_lem hM1 hM hf t hg
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
    obtain ⟨g, rfl⟩ := hc
    rw [OnePoint.IsZeroAt.smul_iff, OnePoint.isZeroAt_infty_iff]
    exact witt_subspace_eq_zero_lem_174 g

end Corollaries
