import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.MatrixLinear.WittSubspaceNs60MatrixLinear706

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)
private theorem combinatorics_graph_le_of_finrank_lem_6 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      logHeightFinrankDef_2 y ≤ Arithmetic2.artinGaloisDef m + (2 * (d : ℝ) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + d) * discrLogAbsDef_6
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := WittSubspaceNs612.WittSubspaceNs60.poly_exists_of_finrank_lem_2 F d hd
  have hD : 1 ≤ discrLogAbsDef_6 F := WittSubspaceNs612.WittSubspaceNs60.discr_abs_le_lem_18
  have hK : logHeightFinrankDef_2 θ ≤ (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have hΔ : Arithmetic2.artinGaloisDef Δ ≤ (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F := hT.prop_fld_2354
  have h_ne_zero_hyp_1882 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.supp_sum_mem_lem_2 x, e2, hy]
    ring
  have h_le_hyp_10234 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := WittSubspaceComplexNs.finrank_le_lem_80 y _ h_le_hyp_10234
  rw [hd, WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140] at h1
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHeightFinrankDef_2 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic2.artinGaloisDef Δ + Arithmetic2.artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    intro a _
    have r1 := WittSubspaceNs612.WittSubspaceNs60.witt_subspace_le_lem_138 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : Arithmetic2.artinGaloisDef (co x a % (Δ * m)) ≤ Arithmetic2.artinGaloisDef (Δ * m) := by
      apply WittSubspaceNs612.WittSubspaceNs60.log_abs_le_lem_16
      have hn := Int.emod_nonneg (co x a) h_ne_zero_hyp_1882
      have hl := Int.emod_lt (co x a) h_ne_zero_hyp_1882
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have matrix_linear_le_lem_238 := WittSubspaceNs612.WittSubspaceNs60.log_abs_le_lem_66 Δ m
    have matrix_linear_le_lem_1950 := WittSubspaceComplexNs.abs_le_lem_486 θ a
    have val_fld_864 : (a : ℝ) * logHeightFinrankDef_2 θ ≤ d * logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 θ)
    linarith
  have hB : 0 ≤ Arithmetic2.artinGaloisDef Δ + Arithmetic2.artinGaloisDef m + d * logHeightFinrankDef_2 θ := by
    have := WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 Δ; have := WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 θ)
    linarith
  have h2 := WittSubspaceNs612.WittSubspaceNs60.card_sum_le_lem_26 Finset.univ _ hB h_abs_hyp_36
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have core_arithmetic_eq_lem_3242 : ((d : ℝ) - 1) * Arithmetic2.artinGaloisDef Δ ≤ d * Arithmetic2.artinGaloisDef Δ := by nlinarith [WittSubspaceNs612.WittSubspaceNs60.log_le_lem_1324 Δ]
  have h_det_mem_hyp : (d : ℝ) * Arithmetic2.artinGaloisDef Δ ≤ d * ((MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_le_hyp_10174 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * ((MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) * discrLogAbsDef_6 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_le_hyp_12744 : (d : ℝ) ≤ d * discrLogAbsDef_6 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem matrix_linear_le_lem_1292 (d k : ℕ) :
    ((d : ℝ) + 1) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [MatrixLinearNs2016.wittSubspaceDef_212]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem finrank_matrix_log_exists_lem (indep : MatrixDetCardStruct) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, logHeightFinrankDef_2 (y i) ≤ Y) → L + Y + C * discrLogAbsDef_6 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * discrLogAbsDef_6 F ∧
          logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w := by
  classical
  set ArtinGaloisNs842 : ℝ := 2 * (d : ℝ) * (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) + d with h_step_hyp_29712
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (MatrixLinearNs2016.wittSubspaceDef_212 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with val_fld_5610
  set h_step_hyp_5560 : ℝ := max ArtinGaloisNs842 0 with h_step_hyp_3890
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_step_hyp_5560 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [val_fld_5610, hMk]
    exact matrix_linear_le_lem_1292 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_step_hyp_5560 + 3 with hC
  set D : ℝ := discrLogAbsDef_6 F with h_step_hyp_8568
  have hD : 1 ≤ D := WittSubspaceNs612.WittSubspaceNs60.discr_abs_le_lem_18
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_hyp_13376 : 0 ≤ h_step_hyp_5560 := le_max_right _ _
  have h_le_hyp_4646 : ArtinGaloisNs842 ≤ h_step_hyp_5560 := le_max_left _ _
  have h_le_hyp_13714 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [val_fld_5610]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_le_hyp_12362 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_step_hyp_17312 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_step_hyp_5560 * D + 3 * D := by
    rw [hC]; ring
  have h_step_hyp_43588 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right prop_fld_1538 hD
  have h_le_hyp_12744 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right core_arithmetic_exists_lem_828 hD
  have h_le_hyp_1746 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 hK0) (by linarith)
  have h_le_hyp_7138 : ArtinGaloisNs842 * D ≤ h_step_hyp_5560 * D := mul_le_mul_of_nonneg_right h_le_hyp_4646 (by linarith)
  have h_le_hyp_4156 : 0 ≤ h_step_hyp_5560 * D := mul_nonneg h_le_hyp_13376 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_mem_hyp_2608 : 0 ≤ Y := (WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_step_hyp_28538 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_exp_hyp_116 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_log_height_eq_hyp_10 : logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
    have := WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, WittSubspaceNs612.WittSubspaceNs60.log_abs_eq_lem_2 hw1] at this
  have h_log_le_hyp_998 : 0 ≤ Real.log w := Real.log_nonneg h_step_hyp_28538
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_step_hyp_21066
  rcases Nat.eq_zero_or_pos B with hB0 | h_lt_hyp_1470
  ·
    have h_ne_zero_hyp_538 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases matrix_linear_eq_lem_7622 : b = i
        · simp [matrix_linear_eq_lem_7622]
        · simp [matrix_linear_eq_lem_7622]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases matrix_linear_eq_lem_7622 : b = i
        · rw [ite_eq_left matrix_linear_eq_lem_7622, zero_mul, zero_add, mul_one, h_log_height_eq_hyp_10]
          linarith
        · rw [ite_eq_right matrix_linear_eq_lem_7622, zero_mul, zero_add, mul_zero, WittSubspaceNs612.WittSubspaceNs60.log_height_eq_zero_lem_14]
          linarith
      · rw [WittSubspaceNs612.WittSubspaceNs60.log_height_eq_zero_lem_14]
        linarith
      · by_cases matrix_linear_eq_lem_7622 : b = i
        · rw [ite_eq_left matrix_linear_eq_lem_7622, WittSubspaceComplexNs.witt_subspace_eq_zero_lem_246]
          linarith
        · rw [ite_eq_right matrix_linear_eq_lem_7622, WittSubspaceNs612.WittSubspaceNs60.log_height_eq_zero_lem_14]
          linarith
  have hB1 : 1 ≤ B := h_lt_hyp_1470
  have h_discr_finrank_eq_hyp_2 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_eq_hyp_8844 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_hyp_22 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_log_le_hyp_1030 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_eq_hyp_8844
  obtain ⟨θ, f, Δ, co, hT⟩ := WittSubspaceNs612.WittSubspaceNs60.poly_exists_of_finrank_lem_2 F d hd
  have hθ : logHeightFinrankDef_2 θ ≤ K * D := hT.witt_subspace_le_of_inf_place_exp_lem_6
  have h_ne_zero_hyp_2022 := WittSubspaceNs612.WittSubspaceNs60.log_height_ne_zero_lem_4 θ
  have hind := WittSubspaceNs1164.lin_indep_eq_lem_8 d θ hT.linearIndependent
  have h_step_hyp_47216 : Real.log B + (d + 1) * MatrixLinearNs2016.wittSubspaceDef_212 d * discrLogAbsDef_6 F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          MatrixLinearNs2016.wittSubspaceDef_212 d * discrLogAbsDef_6 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_eq_hyp_8844 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        MatrixLinearNs2016.wittSubspaceDef_212 d * discrLogAbsDef_6 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_exp_hyp_116
  have h_eq_hyp_6396 := WittSubspaceNs612.WittSubspaceNs60.matrix_linear_prop_of_log_exp_lem hT y w B hB1 hY hsize h_step_hyp_47216 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (WittSubspaceNs612.WittSubspaceNs60.IsMatrixLinearIffPred66 y w).comap (WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, WittSubspaceNs612.WittSubspaceNs60.matrix_linear_eq_lem_7488]
    refine ⟨0, WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, WittSubspaceNs612.WittSubspaceNs60.matrix_linear_prop_of_sum_lem_104, WittSubspaceNs612.WittSubspaceNs60.matrix_linear_prop_of_sum_lem_104,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_mem_hyp_4258, diff_det_eq_of_matrix_lem_6, h_step_hyp_9184⟩ :=
    indep (μ × Fin d) ((WittSubspaceNs612.WittSubspaceNs60.IsMatrixLinearIffPred66 y w).comap (WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 (d := d)
        θ)) w B
    (by omega) (by omega) hU h_eq_hyp_6396
  rw [← hM] at h_step_hyp_9184
  obtain ⟨e, he⟩ := WittSubspaceNs612.WittSubspaceNs60.matrix_det_ne_zero_of_sum_lem_12 hind hd v diff_det_eq_of_matrix_lem_6
  have h_exists_hyp_354 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i := by
    intro k
    have := h_mem_hyp_4258 (e k)
    rwa [AddSubgroup.mem_comap, WittSubspaceNs612.WittSubspaceNs60.matrix_linear_eq_lem_7488] at this
  choose P U hP using h_exists_hyp_354
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ logHeightFinrankDef_2 t ≤ Arithmetic2.artinGaloisDef (w : ℤ) + ArtinGaloisNs842 * D :=
    fun k => combinatorics_graph_le_of_finrank_lem_6 d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_step_hyp_21222 h_step_hyp_48750 using hres
  choose Q hQ using h_step_hyp_21222
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_le_hyp_5604 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_step_hyp_9184 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have matrix_linear_eq_lem_9940 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_le_hyp_14014 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_eq_hyp_8202 := mul_le_mul_of_nonneg_right h_le_hyp_14014 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have core_arithmetic_eq_lem_23628 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right prop_fld_1538 h5
      have h_dvd_hyp_98 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 h_dvd_hyp_98
      have matrix_linear_eq_lem_662 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have matrix_linear_eq_lem_8308 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [matrix_linear_eq_lem_8308]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_exp_hyp_116]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_step_hyp_50100 : ∀ k i, logHeightFinrankDef_2 (WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have h_step_hyp_4904 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := WittSubspaceNs612.WittSubspaceNs60.matrix_linear_le_of_exp_abs_lem θ (v (e k)) i h_step_hyp_4904 (fun a => h_le_hyp_5604 k (i, a))
    have h2 : (d : ℝ) * logHeightFinrankDef_2 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ core_arithmetic_exists_lem_828
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_eq_hyp_8270 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_eq_hyp_8270]
    exact he
  · intro k i
    have val_fld_5822 : logHeightFinrankDef_2 (T k) ≤ Real.log w + ArtinGaloisNs842 * D := by
      have := h_step_hyp_48750 k
      rwa [WittSubspaceNs612.WittSubspaceNs60.log_abs_eq_lem_2 hw1] at this
    have h_step_hyp_5276 : logHeightFinrankDef_2 (T k * y i) ≤ Real.log w + ArtinGaloisNs842 * D + Y := by
      linarith [WittSubspaceComplexNs.polynomial_rings_le_lem_316 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_step_hyp_50100 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := WittSubspaceNs612.WittSubspaceNs60.matrix_linear_le_lem_1440 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := WittSubspaceComplexNs.witt_subspace_le_lem_850 (WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i) (-(T k * y i))
      rw [WittSubspaceComplexNs.combinatorics_graph_eq_lem_1380] at h1
      have h2 := h_step_hyp_50100 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (logHeightFinrankDef_2 (WittSubspaceNs612.WittSubspaceNs60.matrixLinearDef_706 θ (v (e k)) i)) (logHeightFinrankDef_2 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) := max_le_max h2 h_step_hyp_5276
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ArtinGaloisNs842 * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem abelian_heights_le_lem_4 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem combinatorics_graph_le_lem_1894 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have h_le_hyp_5482 : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ coreArithmeticDef_1626 a b := by
      unfold coreArithmeticDef_1626
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have coreArithmeticDef_2274 : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (h_le_hyp_5482 x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact abelian_heights_le_lem_4 coreArithmeticDef_2274 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((h_le_hyp_5482 n).trans (h3.trans (h.2 n)))

theorem CombinatoricsGraphNs718.matrix_linear_eq_lem_8344 : MatrixLinearNs1300 WittSubspaceNs86.IsFinrankMatrixLogExistsPred4 := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    finrank_matrix_log_exists_lem (matrix_linear_eq_lem_7260 card_lt_lem_22) d μ
  exact ⟨C, hC.trans (by exact_mod_cast combinatorics_graph_le_lem_1894 h _), hP⟩

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
