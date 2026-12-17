module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs2990

open EisensteinSeries Filter Topology Matrix

abbrev AuxNs4230 (M : ℕ) : Type :=
  {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}

theorem zmod_iff_lem_22 (M : ℕ) (x : ℤ) :
    (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) ↔ ((x : ZMod M) = 1 ∨ (x : ZMod M) = -1) := by
  simp [← ZMod.intCast_eq_intCast_iff]

theorem sum_eq_lem_146 (M : ℕ) (σ : SL(2, ℤ)) (τ : ℍ) :
    (complexSumDef_20 M ∣[(4 : ℤ)] σ) τ = ∑' v : AuxNs4230 M, eisSummand 4 (v.1 ᵥ* σ) τ := by
  rw [ModularForm.SL_slash_apply, complexSumDef_20, ← tsum_mul_right]
  congr 1
  ext v
  have h := zpow_ne_zero (4 : ℤ) (denom_ne_zero σ τ)
  rw [eisSummand_SL2_apply, mul_comm _ (eisSummand 4 _ τ), mul_assoc, ← zpow_add₀ (denom_ne_zero σ τ)]
  simp

def complexDef_345 (n : ℕ) : ℍ :=
  UpperHalfPlane.mk (((n : ℂ) + 1) * Complex.I) (by simp; positivity)

theorem complex_norm_eq_lem_23 (w : Fin 2 → ℤ) (τ : ℍ) :
    ‖eisSummand 4 w τ‖ = (Complex.normSq ((w 0 : ℂ) * τ + w 1) ^ 2)⁻¹ := by
  rw [eisSummand, norm_zpow, Complex.normSq_eq_norm_sq, _root_.zpow_neg]
  congr 1
  norm_cast
  ring

theorem complex_eq_lem_483 (w : Fin 2 → ℤ) (n : ℕ) :
    Complex.normSq ((w 0 : ℂ) * complexDef_345 n + w 1) = (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
  simp [complexDef_345, Complex.normSq_apply]
  ring

theorem norm_le_lem_189 (w : Fin 2 → ℤ) (n : ℕ) :
    ‖eisSummand 4 w (complexDef_345 n)‖ ≤ ‖eisSummand 4 w (complexDef_345 0)‖ := by
  rw [complex_norm_eq_lem_23, complex_norm_eq_lem_23, complex_eq_lem_483, complex_eq_lem_483]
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

noncomputable def auxDef_2328 (w : Fin 2 → ℤ) : ℝ :=
  if w 0 = 0 then ((w 1 : ℝ) ^ 4)⁻¹ else 0

theorem complex_tendsto_lem_7 (w : Fin 2 → ℤ) :
    Tendsto (fun n => eisSummand 4 w (complexDef_345 n)) atTop (𝓝 (auxDef_2328 w : ℂ)) := by
  by_cases h : w 0 = 0
  · simp [eisSummand, auxDef_2328, h, _root_.zpow_neg]
  simp only [auxDef_2328, h, ↓reduceIte, Complex.ofReal_zero]
  apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [complex_norm_eq_lem_23, complex_eq_lem_483]
  have h1 : (1 : ℝ) ≤ (w 0 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ w 0 ^ 2 := by nlinarith [Int.one_le_abs h, sq_abs (w 0)]
    exact_mod_cast this
  have h2 : (n : ℝ) + 1 ≤ (w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith [sq_nonneg (w 1 : ℝ), mul_le_mul_of_nonneg_right h1 (sq_nonneg ((n : ℝ) + 1))]
  rw [one_div]
  apply inv_anti₀ (by positivity)
  nlinarith [sq_nonneg ((w 1 : ℝ) ^ 2 + ((w 0 : ℝ) * (n + 1)) ^ 2)]

theorem matrix_injective_lem_3 (σ : SL(2, ℤ)) :
    Function.Injective fun w : Fin 2 → ℤ => w ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) := by
  intro a b h
  have := congrArg (fun w => w ᵥ* ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  simp only [Matrix.vecMul_vecMul] at this
  rwa [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.vecMul_one, Matrix.vecMul_one] at this

theorem norm_lem_8 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : AuxNs4230 M => ‖eisSummand 4 (v.1 ᵥ* σ) (complexDef_345 0)‖ :=
  (summable_norm_eisSummand (k := 4) (by norm_num) (complexDef_345 0)).comp_injective
    ((matrix_injective_lem_3 σ).comp Subtype.val_injective)

theorem norm_le_lem_33 (w : Fin 2 → ℤ) : auxDef_2328 w ≤ ‖eisSummand 4 w (complexDef_345 0)‖ := by
  rw [auxDef_2328]
  split_ifs with h
  · rw [complex_norm_eq_lem_23, complex_eq_lem_483, h]
    apply le_of_eq
    push_cast
    ring
  · exact norm_nonneg _

theorem aux_le_lem_1468 (w : Fin 2 → ℤ) : 0 ≤ auxDef_2328 w := by
  rw [auxDef_2328]
  split_ifs <;> positivity

noncomputable def aux_decl_981 (M : ℕ) (σ : SL(2, ℤ)) : ℝ :=
  ∑' v : AuxNs4230 M, auxDef_2328 (v.1 ᵥ* σ)

theorem aux_lem_32531 (M : ℕ) (σ : SL(2, ℤ)) :
    Summable fun v : AuxNs4230 M => auxDef_2328 (v.1 ᵥ* σ) :=
  (norm_lem_8 M σ).of_nonneg_of_le (fun _ => aux_le_lem_1468 _) (fun _ => norm_le_lem_33 _)

theorem complex_tendsto_lem_13 (M : ℕ) (σ : SL(2, ℤ)) :
    Tendsto (fun n => (complexSumDef_20 M ∣[(4 : ℤ)] σ) (complexDef_345 n)) atTop
      (𝓝 (aux_decl_981 M σ : ℂ)) := by
  simp_rw [sum_eq_lem_146, aux_decl_981, Complex.ofReal_tsum]
  exact tendsto_tsum_of_dominated_convergence (norm_lem_8 M σ)
    (fun v => complex_tendsto_lem_7 _)
    (Eventually.of_forall fun n v => norm_le_lem_189 _ n)


theorem aux_eq_lem_11266 (σ : SL(2, ℤ)) : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := by
  have := σ.2
  rwa [Matrix.det_fin_two] at this

theorem aux_iff_lem_1599 (M : ℕ) (x : ℤ) :
    (-x ≡ 1 [ZMOD M] ∨ -x ≡ -1 [ZMOD M]) ↔ (x ≡ 1 [ZMOD M] ∨ x ≡ -1 [ZMOD M]) := by
  rw [zmod_iff_lem_22, zmod_iff_lem_22]
  push_cast
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]

def auxDef_1558 (σ : SL(2, ℤ)) : Fin 2 → ℤ := ![-σ 1 0, σ 0 0]

theorem matrix_eq_lem_69 (σ : SL(2, ℤ)) (t : ℤ) :
    (t • auxDef_1558 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, t] := by
  ext i
  fin_cases i
  · simp [auxDef_1558, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  · simp [auxDef_1558, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination t * aux_eq_lem_11266 σ

theorem aux_eq_lem_7141 (t : ℤ) : auxDef_2328 ![0, t] = ((t : ℝ) ^ 4)⁻¹ := by
  simp [auxDef_2328]

theorem matrix_eq_lem_234 (σ : SL(2, ℤ)) (v : Fin 2 → ℤ)
    (h : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0) :
    v = (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 1 • auxDef_1558 σ := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h ⊢
  have aux_sym_6395 := aux_eq_lem_11266 σ
  ext i
  fin_cases i
  · simp [auxDef_1558]
    linear_combination σ 1 1 * h - v 0 * aux_sym_6395
  · simp [auxDef_1558]
    linear_combination -(σ 0 1) * h - v 1 * aux_sym_6395

theorem aux_le_lem_4995 (M : ℕ) (σ : SL(2, ℤ)) (h : σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M]) :
    2 ≤ aux_decl_981 M σ := by
  have hu : auxDef_1558 σ 0 ≡ 1 [ZMOD M] ∨ auxDef_1558 σ 0 ≡ -1 [ZMOD M] := by
    rw [show auxDef_1558 σ 0 = -σ 1 0 from rfl, aux_iff_lem_1599]
    exact h
  have aux_sym_6589 : (-auxDef_1558 σ) 0 ≡ 1 [ZMOD M] ∨ (-auxDef_1558 σ) 0 ≡ -1 [ZMOD M] := by
    rw [show (-auxDef_1558 σ) 0 = σ 1 0 by simp [auxDef_1558]]
    exact h
  have hpq : (⟨auxDef_1558 σ, hu⟩ : AuxNs4230 M) ≠ ⟨-auxDef_1558 σ, aux_sym_6589⟩ := by
    intro hpq
    have h0 := congrArg (fun x : AuxNs4230 M => x.1 0) hpq
    have h1 := congrArg (fun x : AuxNs4230 M => x.1 1) hpq
    simp only [auxDef_1558, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h_step_42554 : σ 1 0 = 0 := by omega
    have h_step_44196 : σ 0 0 = 0 := by omega
    have := aux_eq_lem_11266 σ
    rw [h_step_42554, h_step_44196] at this
    simp at this
  have hsum := (aux_lem_32531 M σ).sum_le_tsum {⟨auxDef_1558 σ, hu⟩, ⟨-auxDef_1558 σ, aux_sym_6589⟩}
    (fun _ _ => aux_le_lem_1468 _)
  rw [Finset.sum_pair hpq] at hsum
  have e1 : auxDef_1558 σ ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
    simpa using matrix_eq_lem_69 σ 1
  have e2 : (-auxDef_1558 σ) ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ) = ![0, -1] := by
    simpa using matrix_eq_lem_69 σ (-1)
  simp only [e1, e2, aux_eq_lem_7141] at hsum
  norm_num at hsum
  exact hsum

theorem aux_lem_30565 :
    HasSum (fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) (π ^ 4 / 45) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  have h' : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (π ^ 4 / 90) := by
    convert h using 1
    · funext n
      push_cast
      rw [one_div]
    · simp
  have h_step_9230 : (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) = fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    ring
  have h_step_26572 : (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) =
      fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹ := by
    funext n
    push_cast
    congr 1
    ring
  have hpos : HasSum (fun n : ℕ => ((((n : ℤ) + 1 : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_step_9230]
    exact h'
  have hneg : HasSum (fun n : ℕ => (((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 4)⁻¹) (π ^ 4 / 90) := by
    rw [h_step_26572]
    exact h'
  convert HasSum.of_add_one_of_neg_add_one (f := fun t : ℤ => ((t : ℝ) ^ 4)⁻¹) hpos hneg using 1
  simp
  ring

theorem aux_lt_lem_1001 (M : ℕ) (σ : SL(2, ℤ))
    (h : ¬(σ 1 0 ≡ 1 [ZMOD M] ∨ σ 1 0 ≡ -1 [ZMOD M])) : aux_decl_981 M σ < 2 := by
  set F : (Fin 2 → ℤ) → ℝ := {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}.indicator
    (fun v => auxDef_2328 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ))) with hF
  have h1 : aux_decl_981 M σ = ∑' v, F v :=
    tsum_subtype {v : Fin 2 → ℤ | v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]}
      (fun v => auxDef_2328 (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)))
  have hu0 : auxDef_1558 σ ≠ 0 := by
    intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [auxDef_1558, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have := aux_eq_lem_11266 σ
    rw [h0, h1] at this
    simp at this
  have hinj : Function.Injective fun t : ℤ => t • auxDef_1558 σ := smul_left_injective ℤ hu0
  have hsupp : Function.support F ⊆ Set.range fun t : ℤ => t • auxDef_1558 σ := by
    intro v aux_sym_6589
    rw [Function.mem_support, hF, Set.indicator_apply] at aux_sym_6589
    split_ifs at aux_sym_6589 with hmem
    · have h0 : (v ᵥ* (σ : Matrix (Fin 2) (Fin 2) ℤ)) 0 = 0 := by
        by_contra h0
        exact aux_sym_6589 (by simp [auxDef_2328, h0])
      exact ⟨_, (matrix_eq_lem_234 σ v h0).symm⟩
    · exact absurd rfl aux_sym_6589
  have h2 : ∑' v, F v = ∑' t : ℤ, F (t • auxDef_1558 σ) := (hinj.tsum_eq hsupp).symm
  set k : ℤ → ℝ := fun t => ((t : ℝ) ^ 4)⁻¹ with hk
  have aux_sym_1427 : Summable k := aux_lem_30565.summable
  set aux_sym_5336 : ℤ → ℝ := fun t => if t = 1 then 0 else k t with aux_sym_6640
  set aux_sym_5555 : ℤ → ℝ := fun t => if t = -1 then 0 else aux_sym_5336 t with aux_sym_969
  have h_step_5665 : Summable aux_sym_5336 := aux_sym_1427.of_nonneg_of_le (fun t => by simp only [aux_sym_6640, hk]; split_ifs <;> positivity)
    (fun t => by simp only [aux_sym_6640, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_step_16101 : Summable aux_sym_5555 := h_step_5665.of_nonneg_of_le
    (fun t => by simp only [aux_sym_969, aux_sym_6640, hk]; split_ifs <;> positivity)
    (fun t => by simp only [aux_sym_969, aux_sym_6640, hk]; split_ifs <;> first | positivity | exact le_rfl)
  have h_step_12338 : ∀ t : ℤ, F (t • auxDef_1558 σ) ≤ aux_sym_5555 t := by
    intro t
    rw [hF, Set.indicator_apply]
    split_ifs with hmem
    · rw [matrix_eq_lem_69, aux_eq_lem_7141]
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, auxDef_1558, Matrix.cons_val_zero,
        smul_eq_mul] at hmem
      simp only [aux_sym_969, aux_sym_6640, hk]
      split_ifs with aux_sym_799 aux_sym_4050
      · subst aux_sym_799
        rw [neg_one_mul, neg_neg] at hmem
        exact absurd hmem h
      · subst aux_sym_4050
        rw [one_mul, aux_iff_lem_1599] at hmem
        exact absurd hmem h
      · exact le_rfl
    · simp only [aux_sym_969, aux_sym_6640, hk]
      split_ifs <;> positivity
  have hFs : Summable fun t : ℤ => F (t • auxDef_1558 σ) := h_step_16101.of_nonneg_of_le
    (fun t => Set.indicator_nonneg (fun _ _ => aux_le_lem_1468 _) _) h_step_12338
  have hle : aux_decl_981 M σ ≤ ∑' t, aux_sym_5555 t := by
    rw [h1, h2]
    exact hFs.tsum_le_tsum h_step_12338 h_step_16101
  have e1 := aux_sym_1427.tsum_eq_add_tsum_ite 1
  have e2 := h_step_5665.tsum_eq_add_tsum_ite (-1)
  have h_step_3333 : k 1 = 1 := by simp [hk]
  have h_step_45744 : aux_sym_5336 (-1) = 1 := by norm_num [aux_sym_6640, hk]
  have h_step_8531 : (fun n => if n = (1 : ℤ) then 0 else k n) = aux_sym_5336 := rfl
  have h_step_54234 : (fun n => if n = (-1 : ℤ) then 0 else aux_sym_5336 n) = aux_sym_5555 := rfl
  rw [h_step_8531] at e1
  rw [h_step_54234] at e2
  rw [aux_lem_30565.tsum_eq, h_step_3333] at e1
  rw [h_step_45744] at e2
  have hpi : π ^ 4 < 3.15 ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
  norm_num at hpi
  linarith

theorem aux_sym_5609 (M : ℕ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) {v : Fin 2 → ℤ}
    (aux_sym_6589 : v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]) :
    (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ 1 [ZMOD M] ∨
      (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 ≡ -1 [ZMOD M] := by
  rw [zmod_iff_lem_22] at aux_sym_6589 ⊢
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  push_cast
  rcases hγ with hγ | hγ
  · rw [Gamma1_mem] at hγ
    rw [hγ.1, hγ.2.2]
    simpa using aux_sym_6589
  · rw [Gamma1_mem] at hγ
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hγ
    have h0 : (γ 0 0 : ZMod M) = -1 := by linear_combination -hγ.1
    have h1 : (γ 1 0 : ZMod M) = 0 := by linear_combination -hγ.2.2
    rw [h0, h1]
    rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589 <;> simp [aux_sym_6589]

theorem aux_mem_lem_2036 {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    γ⁻¹ ∈ Gamma1 M ∨ -γ⁻¹ ∈ Gamma1 M :=
  hγ.imp (Subgroup.inv_mem _) fun h => by
    rw [neg_inv]
    exact Subgroup.inv_mem _ h

def matrixDef_357 (M : ℕ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M ∨ -γ ∈ Gamma1 M) :
    AuxNs4230 M ≃ AuxNs4230 M where
  toFun v := ⟨v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), aux_sym_5609 M hγ v.2⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), aux_sym_5609 M (aux_mem_lem_2036 hγ) v.2⟩
  left_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]
  right_inv v := Subtype.ext <| by
    simp only [Matrix.vecMul_vecMul]
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.vecMul_one]

end AuxNs2990

open AuxNs2990 in
theorem aux_lem_10490 : AuxNs2990 := by
  intro M hM γ
  constructor
  · intro hγ
    have key : ∀ σ : SL(2, ℤ), aux_decl_981 M (γ * σ) = aux_decl_981 M σ := fun σ => by
      have h1 := complex_tendsto_lem_13 M (γ * σ)
      rw [SlashAction.slash_mul, hγ] at h1
      exact_mod_cast tendsto_nhds_unique h1 (complex_tendsto_lem_13 M σ)
    have aux_sym_10077 : ∀ d : ℤ,
        γ 1 0 * d + γ 1 1 ≡ 1 [ZMOD M] ∨ γ 1 0 * d + γ 1 1 ≡ -1 [ZMOD M] := by
      intro d
      let σ : SL(2, ℤ) := ⟨!![d, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
      have hσ : σ 1 0 = 1 := by simp [σ]
      have h2 : 2 ≤ aux_decl_981 M σ := aux_le_lem_4995 M σ (Or.inl (by rw [hσ]))
      have h_step_49223 : (γ * σ) 1 0 = γ 1 0 * d + γ 1 1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
      by_contra aux_sym_8036
      rw [← h_step_49223] at aux_sym_8036
      have := aux_lt_lem_1001 M (γ * σ) aux_sym_8036
      rw [key] at this
      linarith
    have hA := aux_sym_10077 0
    have hB := aux_sym_10077 1
    have hC := aux_sym_10077 2
    rw [zmod_iff_lem_22] at hA hB hC
    push_cast at hA hB hC
    simp only [mul_zero, zero_add, mul_one] at hA hB
    have aux_sym_6395 := congrArg (Int.cast : ℤ → ZMod M) (aux_eq_lem_11266 γ)
    push_cast at aux_sym_6395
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
    · exact Or.inl ⟨by linear_combination aux_sym_6395 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        hA, hc⟩
    · exact Or.inr ⟨by linear_combination aux_sym_6395 - (γ 0 0 : ZMod M) * hA + (γ 0 1 : ZMod M) * hc,
        by linear_combination -hA, by linear_combination -hc⟩
  · intro hγ
    funext τ
    rw [sum_eq_lem_146, complexSumDef_20]
    exact (matrixDef_357 M γ hγ).tsum_eq (fun v => EisensteinSeries.eisSummand 4 v.1 τ)

end AuxNs3019
