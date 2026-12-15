module
public import Proofs.AbelianHeights.CorollariesMatrixDet74

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace MatrixLinearNs1166

open EisensteinSeries Filter Topology Matrix

abbrev CombinatoricsGraphNs668 (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem zmod_iff_lem_76 (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem matrix_linear_prop_of_sum_lem_16 (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (sumDef_166 M ∣[(4 : ℤ)] σ) τ = ∑' v : CombinatoricsGraphNs668 M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, sumDef_166, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def normDef_14 (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem norm_eq_lem_234 (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem matrix_linear_eq_lem_9020 (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * normDef_14 n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [normDef_14, Complex.normSq_apply]
  ring

theorem norm_le_lem_758 (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (normDef_14 n)‖ ≤ ‖eisSummand 4 w (normDef_14 0)‖ := by
  rw [norm_eq_lem_234, norm_eq_lem_234, matrix_linear_eq_lem_9020, matrix_linear_eq_lem_9020]
  simp only [Nat.cast_zero, zero_add, mul_one]
  by_cases h : w = 0
  · simp [h]
  have hw : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! hw
    exact h (funext fun i => by fin_cases i <;> simp [hw.1, hw.2])
  have hpos : 0 < (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 := by
    rcases hw with hw | hw
    · have : (0 : ℝ) < (w 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 1 : ℝ)]
    · have : (0 : ℝ) < (w 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (w 0 : ℝ)]
  apply inv_anti₀ (by positivity)
  apply pow_le_pow_left₀ hpos.le
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp
  nlinarith [sq_nonneg (w 0 : ℝ), mul_le_mul_of_nonneg_left this (sq_nonneg (w 0 : ℝ))]

noncomputable def matrixDef_180 (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem tendsto_eq_lem_442 (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (normDef_14 n)) atTop (𝓝 (matrixDef_180 w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, matrixDef_180, h, _root_.zpow_neg]
  simp only [matrixDef_180, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_eq_lem_234, matrix_linear_eq_lem_9020]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem matrix_eq_of_inj_lem_2 (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem norm_eq_lem_116 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : CombinatoricsGraphNs668 M => ‖eisSummand 4 (v.1 ᵥ* σ) (normDef_14 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (normDef_14 0)).comp_injective
    ((matrix_eq_of_inj_lem_2 σ).comp Subtype.val_injective)

theorem norm_le_lem_128 (w : Fin 2 → ℤ) : matrixDef_180 w ≤ ‖eisSummand 4 w (normDef_14 0)‖ := by
  rw [matrixDef_180]
  split_ifs with h
  · rw [norm_eq_lem_234, matrix_linear_eq_lem_9020, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem matrix_linear_le_lem_356 (w : Fin 2 → ℤ) : 0 ≤ matrixDef_180 w := by
  rw [matrixDef_180]
  split_ifs <;> positivity

noncomputable def witt_subspace_ne_zero_lem_284 (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : CombinatoricsGraphNs668 M, matrixDef_180 (v.1 ᵥ* σ)

theorem matrix_linear_eq_lem_13706 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : CombinatoricsGraphNs668 M => matrixDef_180 (v.1 ᵥ* σ) :=
  (norm_eq_lem_116 M σ).of_nonneg_of_le (fun _ => matrix_linear_le_lem_356 _) (fun _ => norm_le_lem_128 _)

theorem tendsto_dvd_lem (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (sumDef_166 M ∣[(4 : ℤ)] σ) (normDef_14 n)) atTop
      (𝓝 (witt_subspace_ne_zero_lem_284 M σ : ℂ)) := by
  simp_rw [matrix_linear_prop_of_sum_lem_16, witt_subspace_ne_zero_lem_284, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (norm_eq_lem_116 M σ)
    (fun v => tendsto_eq_lem_442 _)
    (Eventually.of_forall fun n v => norm_le_lem_758 _ n)


theorem det_eq_of_matrix_lem_174 (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem matrix_linear_iff_lem_980 (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [zmod_iff_lem_76, zmod_iff_lem_76]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def matrixDef_124 (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem matrix_eq_lem_590 (σ : SL(2, ℤ)) (t : ℤ) :
    (t • matrixDef_124 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [matrixDef_124, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [matrixDef_124, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * det_eq_of_matrix_lem_174 σ

theorem matrix_eq_zero_lem_128 (t : ℤ) : matrixDef_180 ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [matrixDef_180]

theorem matrix_eq_lem_2042 (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • matrixDef_124 σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have diff_det_eq_of_matrix_lem_6 := det_eq_of_matrix_lem_174 σ
  ext i
  fin_cases i
  · simp [matrixDef_124]
    linear_combination σ 1 1 * h - v 0 * diff_det_eq_of_matrix_lem_6
  · simp [matrixDef_124]
    linear_combination -(σ 0 1) * h - v 1 * diff_det_eq_of_matrix_lem_6

theorem matrix_linear_le_lem_1154 (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ witt_subspace_ne_zero_lem_284 M σ := by
  have hu : matrixDef_124 σ 0 ≡ 1 [ZMOD M] ∨ matrixDef_124 σ 0 ≡ -1 [ZMOD M] := by
    rw [show matrixDef_124 σ 0 = -σ 1 0 from rfl, matrix_linear_iff_lem_980]
    exact h
  have core_arithmetic_eq_lem_15176 : (-matrixDef_124 σ) 0 ≡ 1 [ZMOD M] ∨ (-matrixDef_124 σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-matrixDef_124 σ) 0 = σ 1 0 by simp [matrixDef_124]]
    exact h
  have hpq : (⟨matrixDef_124 σ, hu⟩ : CombinatoricsGraphNs668 M) ≠ ⟨-matrixDef_124 σ, core_arithmetic_eq_lem_15176⟩ := by
    intro hpq
    have h0 := congrArg (fun x : CombinatoricsGraphNs668 M => x.1 0) hpq
    have h1 := congrArg (fun x : CombinatoricsGraphNs668 M => x.1 1) hpq
    simp only [matrixDef_124, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h_step_hyp_48100 : σ 1 0 = 0 := by omega
    have h_step_hyp_49946 : σ 0 0 = 0 := by omega
    have := det_eq_of_matrix_lem_174 σ
    rw [h_step_hyp_48100, h_step_hyp_49946] at this
    simp at this
  have hsum := (matrix_linear_eq_lem_13706 M σ).sum_le_tsum {⟨matrixDef_124 σ, hu⟩, ⟨-matrixDef_124 σ, core_arithmetic_eq_lem_15176⟩}
    (fun _ _ => matrix_linear_le_lem_356 _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : matrixDef_124 σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using matrix_eq_lem_590 σ 1
  have e2 : (-matrixDef_124 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using matrix_eq_lem_590 σ (-1)
  simp only [e1, e2, matrix_eq_zero_lem_128] at hsum
  norm_num at hsum
  exact hsum

theorem has_sum_eq_lem_42 :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have h_eq_hyp_1584 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have h_eq_hyp_4586 : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_eq_hyp_1584]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_eq_hyp_4586]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem matrix_linear_lt_lem_348 (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : witt_subspace_ne_zero_lem_284 M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => matrixDef_180 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : witt_subspace_ne_zero_lem_284 M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => matrixDef_180 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : matrixDef_124 σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [matrixDef_124, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := det_eq_of_matrix_lem_174 σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • matrixDef_124 σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • matrixDef_124 σ := by
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support, hF, Set.indicator_apply] at core_arithmetic_eq_lem_15176
    split_ifs at core_arithmetic_eq_lem_15176 with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact core_arithmetic_eq_lem_15176 (by simp [matrixDef_180, h0])
      exact ⟨_, (matrix_eq_lem_2042 σ v h0).symm⟩
    · exact absurd rfl core_arithmetic_eq_lem_15176
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • matrixDef_124 σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have matrix_linear_exists_of_surj_lem : Summable k := has_sum_eq_lem_42.summable
  set linear_recurrence_eq_lem_486 : ℤ → ℝ := fun t => if t = 1 then 0 else k t with schemes_curves_mem_lem_272
  set linear_recurrence_eq_lem_500 : ℤ → ℝ := fun t => if t = -1 then 0 else linear_recurrence_eq_lem_486 t with core_arithmetic_eq_lem_1694
  have h_step_hyp_6486 : Summable linear_recurrence_eq_lem_486 := matrix_linear_exists_of_surj_lem.of_nonneg_of_le (fun t => by simp only [schemes_curves_mem_lem_272, hk]; split_ifs <;> positivity)
    (fun t => by simp only [schemes_curves_mem_lem_272, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_step_hyp_18226 : Summable linear_recurrence_eq_lem_500 := h_step_hyp_6486.of_nonneg_of_le
    (fun t => by simp only [core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272, hk]; split_ifs <;> positivity)
    (fun t => by simp only [core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_abs_hyp_36 : ∀ t : ℤ, F (t • matrixDef_124 σ) ≤ linear_recurrence_eq_lem_500 t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [matrix_eq_lem_590, matrix_eq_zero_lem_128]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, matrixDef_124, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272, hk]
      split_ifs with core_arithmetic_eq_lem_1284 polynomial_rings_eq_lem_2624
      · subst core_arithmetic_eq_lem_1284
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst polynomial_rings_eq_lem_2624
        rw [one_mul, matrix_linear_iff_lem_980] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [core_arithmetic_eq_lem_1694, schemes_curves_mem_lem_272, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • matrixDef_124 σ) := h_step_hyp_18226.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => matrix_linear_le_lem_356 _) _) h_abs_hyp_36
  have hle : witt_subspace_ne_zero_lem_284 M σ ≤ ∑' t, linear_recurrence_eq_lem_500 t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum h_abs_hyp_36 h_step_hyp_18226
  have e1 := matrix_linear_exists_of_surj_lem.tsum_eq_add_tsum_ite 1
  have e2 := h_step_hyp_6486.tsum_eq_add_tsum_ite (-1)
  have h_step_hyp_3788 : k 1 = 1 := by simp [hk]
  have h_step_hyp_51650 : linear_recurrence_eq_lem_486 (-1) = 1 := by norm_num [schemes_curves_mem_lem_272, hk]
  have h_eq_hyp_1474 : (fun n => if n = (1 : ℤ) then 0 else k n) = linear_recurrence_eq_lem_486 := rfl
  have h_eq_hyp_9496 : (fun n => if n = (-1 : ℤ) then 0 else linear_recurrence_eq_lem_486 n) = linear_recurrence_eq_lem_500 := rfl
  rw [h_eq_hyp_1474] at e1
  rw [h_eq_hyp_9496] at e2
  rw [has_sum_eq_lem_42.tsum_eq, h_step_hyp_3788] at e1
  rw [h_step_hyp_51650] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem matrix_mem_lem_136 (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (core_arithmetic_eq_lem_15176 : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [zmod_iff_lem_76] at core_arithmetic_eq_lem_15176 ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using core_arithmetic_eq_lem_15176
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176 <;> simp [core_arithmetic_eq_lem_15176]

theorem matrix_linear_mem_lem_2076 {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def matrixLinearDef_1606 (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    CombinatoricsGraphNs668 M ≃ CombinatoricsGraphNs668 M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), matrix_mem_lem_136 M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), matrix_mem_lem_136 M (matrix_linear_mem_lem_2076 hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end MatrixLinearNs1166

open MatrixLinearNs1166 in
theorem matrix_linear_eq_lem_4412 : MatrixLinearNs1166 := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), witt_subspace_ne_zero_lem_284 M (γ * σ) = witt_subspace_ne_zero_lem_284 M σ := fun σ => by
      have h1 := tendsto_dvd_lem M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (tendsto_dvd_lem M σ)
    have artin_galois_le_lem_3434 : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ witt_subspace_ne_zero_lem_284 M σ := matrix_linear_le_lem_1154 M σ (Or.inl (by rw [hσ]))
      have h_eq_hyp_8612 : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra coeff_ne_zero_of_val_lem
      rw [← h_eq_hyp_8612] at coeff_ne_zero_of_val_lem
      have := matrix_linear_lt_lem_348 M (γ * σ) coeff_ne_zero_of_val_lem
      rw [key] at this
      linarith
    have hA := artin_galois_le_lem_3434 0
    have hB := artin_galois_le_lem_3434 1
    have hC := artin_galois_le_lem_3434 2
    rw [zmod_iff_lem_76] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have diff_det_eq_of_matrix_lem_6 := congrArg (Int.cast : ℤ → ZMod M) (det_eq_of_matrix_lem_174 γ)
    push_cast at diff_det_eq_of_matrix_lem_6
    have h2 : (2 : ZMod M) ≠ 0 := by
      have : ((2 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    have h4 : (4 : ZMod M) ≠ 0 := by
      have : ((4 : ℕ) : ZMod M) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      exact_mod_cast this
    rw [Gamma1_mem, Gamma1_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC
    all_goals first
      | exact (h2 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h2 (by linear_combination -(hC - 2 * hB + hA))).elim
      | exact (h4 (by linear_combination hC - 2 * hB + hA)).elim
      | exact (h4 (by linear_combination -(hC - 2 * hB + hA))).elim
      | skip
    all_goals
      have hc : (γ 1 0 : ZMod M) = 0 := by linear_combination hB - hA
    · exact Or.inl ⟨by linear_combination diff_det_eq_of_matrix_lem_6 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination diff_det_eq_of_matrix_lem_6 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [matrix_linear_prop_of_sum_lem_16, sumDef_166]
    exact (matrixLinearDef_1606 M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end Corollaries
