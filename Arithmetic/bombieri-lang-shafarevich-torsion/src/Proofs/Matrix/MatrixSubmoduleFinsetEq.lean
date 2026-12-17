import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixFinsetSumEq2
import Proofs.Matrix.MatrixComplexFinsetEq6

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9716.P.AuxStruct228
open Matrix
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_7418)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem eq_of_matrix_lem_226 {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : aux_sym_364 R a i k = (a i k : R) := rfl
theorem aux_le_lem_10267 {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem le_of_matrix_card_lem {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (aux_le_lem_10267 (aux_le_lem_10267 hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem aux_lem_8945 (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = aux_sym_364 ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : aux_sym_270 Z {a | aux_sym_364 ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = aux_sym_364 ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = aux_sym_364 ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have aux_sym_7538 := fun i => (hf i).1
  choose z aux_sym_3994 aux_sym_490 using fun i => (hf i).2
  have k : aux_sym_364 ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, aux_sym_3994, eq_of_matrix_lem_226, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show aux_sym_364 ℚ (z l) ∈ W from aux_sym_3994 l ▸ aux_sym_7538 l, fun i j => (aux_sym_490 l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show aux_sym_364 ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (aux_sym_7538 l)
  have : |aux_sym_364 ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, aux_sym_3994, eq_of_matrix_lem_226, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast aux_sym_490 l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [eq_of_matrix_lem_226] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : aux_sym_364 ℝ a * j = j' * aux_sym_364 ℝ a) (h : AuxNs262 1 (aux_sym_10109.matrixDef_266 j') E) : AuxNs262 1 (aux_sym_10109.matrixDef_266 j) (aᵀ * E * a) := by
  obtain ⟨aux_sym_4775, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : aux_sym_364 ℝ a' * aux_sym_364 ℝ a = (δ : ℝ) • 1 := by
    rw [← aux_sym_1428, e]
    ext i k
    rw [eq_of_matrix_lem_226, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [aux_sym_10109.matrixDef_266]⟩
  · have : aux_sym_364 ℝ a' * aux_sym_364 ℝ a * (j * j) = aux_sym_364 ℝ a' * aux_sym_364 ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from aux_sym_4775]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := aux_sym_364 ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (aux_sym_364 ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * aux_sym_364 ℝ E) * _ = jᵀ * aux_sym_364 ℝ (aᵀ * E * a)
    rw [aux_sym_1428, aux_sym_1428, conjTranspose_eq_transpose_of_trivial, show aux_sym_364 ℝ aᵀ = (aux_sym_364 ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : aux_sym_3628 h}
theorem aux_lem_9372 (m : τ ∈ aux_sym_5808 h) : (-aux_sym_822 τ)ᵀ * aux_sym_364 ℝ (-J (Fin h) ℤ) = aux_sym_9078.aux_sym_9137 τ := by
  have : aux_sym_364 ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [eq_of_matrix_lem_858, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((aux_sym_9078.aux_lem_18853 h).1 τ m).2.1
theorem aux_lem_31040 (m : τ ∈ aux_sym_5808 h) : AuxNs262 1 (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (aux_sym_822 τ) (aux_sym_822 τ)).trans ((aux_sym_9078.aux_lem_18853 h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (aux_lem_9372 m)).mpr ((aux_sym_9078.aux_lem_18853 h).1 τ m).2.2.1⟩, fun s => by simp [aux_sym_10109.matrixDef_266]⟩
theorem aux_eq_lem_1324 : aux_sym_5093 (-aux_sym_822 τ) = aux_sym_9078.aux_decl_364 τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (aux_sym_9078.aux_sym_4713 𝔥) (x := aux_sym_822 τ))
theorem aux_le_lem_701 (i k : aux_sym_6975 h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem aux_le_lem_10351 (k R X : ℕ) : R ≤ aux_sym_9569 k R X :=
  (aux_sym_3620.aux_le_lem_6896 k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end aux_sym_9716.P.AuxStruct228

open Matrix aux_sym_9716.P.AuxStruct228 Fintype in
theorem aux_sym_9716.P.aux_sym_4448 (red : aux_sym_9716.auxDef_12687) (aux_sym_3763 : aux_sym_9716.auxDef_3040) (aux_sym_8430 : aux_sym_9716.auxDef_13383) (gen : aux_sym_9716.aux_sym_8992) (hpr : aux_sym_9716.matrixDef_260) (num : aux_sym_9716.AuxNs1720) : aux_sym_9716.matrixDef_70 := by
  intro ι _ _ h R X τ j ⟨aux_sym_7269, sc⟩ ⟨a, b, aux_sym_10261, aux_sym_10368, aux_sym_8152⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (aux_sym_9078.aux_sym_6975 h) = h + h := by simp
  have c1 : card ι ≤ card (aux_sym_9078.aux_sym_6975 h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← aux_sym_10261]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, aux_sym_7635, wt⟩ := red Unit ι (.matrixDef_266 j) 1 ⟨_, pull one_pos (aux_sym_10261.trans (one_smul _ _).symm) aux_sym_10368 (aux_lem_31040 m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : aux_sym_364 ℝ γ.1 * j₁ = j * aux_sym_364 ℝ γ.1 := g1.1
  replace g2 : aux_sym_364 ℝ γ⁻¹.1 * j = j₁ * aux_sym_364 ℝ γ⁻¹.1 := g2.1
  have aux_sym_1006 : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, aux_sym_10261, Matrix.one_mul, Units.inv_mul]
  have h_step_31214 : aux_sym_364 ℝ (a * γ.1) * j₁ = -aux_sym_9078.aux_sym_822 τ * aux_sym_364 ℝ (a * γ.1) := by rw [aux_sym_1428, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, aux_sym_10368, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (aux_sym_3763 ι h R X τ j₁ aux_sym_7269 hR ⟨_, _, aux_sym_1006, h_step_31214, by
    rw [aux_sym_1428, Matrix.mul_assoc, aux_sym_8152, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have aux_sym_6612 : (0 : ℝ) < aux_sym_9078.N.aux_sym_27 h := Nat.cast_pos.2 (aux_sym_9078.N.aux_lt_lem_743 h)
  obtain ⟨c', aux_sym_9789, c0, aux_sym_9858⟩ := aux_sym_9078.aux_lem_20946 h (1 / aux_sym_9078.N.aux_sym_27 h) (one_div_pos.2 aux_sym_6612) R aux_sym_7269 (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have aux_sym_1305 : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min aux_sym_1305 c0
  have aux_sym_4813 := (aux_sym_9858 τ core.1).1
  rw [← aux_lem_9372 m] at aux_sym_4813
  have aux_sym_9634 : (card ι + 1).factorial ≤ aux_sym_3620.E 2 R :=
    aux_sym_3620.up (aux_sym_3620.aux_sym_10407 aux_sym_7269 (aux_sym_3620.Le.aux_lem_357 (aux_sym_3620.Le.add (aux_sym_3620.Le.aux_decl_256 (by omega)) aux_sym_3620.Le.aux_sym_373)))
  have aux_sym_10448 := aux_sym_8430 Unit ι (aux_sym_9078.aux_sym_6975 h) (.matrixDef_266 j₁) (.matrixDef_266 (-aux_sym_9078.aux_sym_822 τ)) (aux_sym_3620.E 2 R) N _ 1 E₁ _ w _ ⊥ (aux_sym_7269.E 2) (aux_sym_3620.aux_sym_8093 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 aux_sym_9634
      · exact aux_sym_9789) aux_sym_7635 (aux_lem_31040 m) ((aux_sym_9078.aux_lem_22147 ι ι _ _ _ aux_sym_1305 wt).1 _ m0 (min_le_left _ _))
    ((aux_sym_9078.aux_lem_22147 _ ι _ _ _ c0 aux_sym_4813).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, aux_sym_2926⟩ := gen ι (aux_sym_9078.aux_sym_6975 h) R _ _ aux_sym_7269 (by omega) aux_sym_10448
    ⟨a * γ.1, ⟨h_step_31214, fun s _ => by simp [aux_sym_10109.matrixDef_266]⟩, 1, one_pos, _, aux_sym_1006.trans (one_smul _ _).symm⟩
  have aux_sym_3129 : aux_sym_9569 1 R (aux_sym_9569 12 (aux_sym_3620.E 2 R) N) ≤ aux_sym_9569 16 R X := num.1 1 15 16 R _ X aux_sym_7269 (by omega) (by omega) (by
    rw [aux_sym_9569, aux_sym_3620.aux_eq_lem_9873]
    exact num.1 14 4 15 R N X aux_sym_7269 (by omega) (by omega) hN)
  have aux_sym_2778 := aux_le_lem_10351 16 R X
  have y2 := (num.2.1 16 R X aux_sym_7269).1
  have h_step_28263 : aux_sym_9569 16 R X ^ 8 ≤ aux_sym_9569 17 R X := ((num.2.1 0 R _ aux_sym_7269).2.2 8 (le_trans (by norm_num) aux_sym_7269)).2.1.trans (num.1 1 16 17 R _ X aux_sym_7269 (by omega) (by omega) le_rfl)
  have aux_sym_9215 : aux_sym_9569 17 R X ^ card ι ≤ aux_sym_9569 24 R X := ((num.2.1 0 R _ aux_sym_7269).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X aux_sym_7269 (by omega) (by omega) le_rfl)
  have h_step_20990 : aux_sym_9569 17 R X ≤ aux_sym_9569 24 R X := num.1 17 0 24 R X X aux_sym_7269 (by omega) (by omega) (num.2.1 0 R X aux_sym_7269).1
  have aux_sym_8407 : ∀ i k, |a₁ i k| ≤ aux_sym_9569 16 R X := fun i k => (aux_sym_2926 i k).1.trans (Nat.cast_le.2 aux_sym_3129)
  have aux_sym_6691 : ∀ i k, |a₁' i k| ≤ aux_sym_9569 16 R X := fun i k => (aux_sym_2926 k i).2.trans (Nat.cast_le.2 aux_sym_3129)
  generalize aux_sym_9569 16 R X = Y at aux_sym_2778 y2 h_step_28263 aux_sym_8407 aux_sym_6691
  have aux_sym_6754 : 1 ≤ Y := le_trans (by norm_num) (le_trans aux_sym_7269 aux_sym_2778)
  have aux_sym_2906 : card (aux_sym_9078.aux_sym_6975 h) ≤ Y := by omega
  have aux_sym_4386 : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ aux_sym_9569 17 R X := fun k l => (Nat.pow_le_pow_right aux_sym_6754 l).trans h_step_28263
  have aux_sym_2622 := le_of_matrix_card_lem (p := a₁ᵀ) (fun i k => aux_sym_8407 k i) (fun i k => (aux_le_lem_701 i k).trans (Nat.one_le_cast.2 aux_sym_6754)) aux_sym_8407 aux_sym_2906
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (aux_lem_31040 m)).2.1, aux_lem_8945 (aux_sym_5093 j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans h_step_20990) ?_,
    fun i k => (aux_sym_2622 i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans h_step_20990)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) aux_sym_2622).trans ?_)⟩
  · have H := hpr ι (aux_sym_9078.aux_sym_6975 h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, aux_sym_4537, rfl⟩ := (H y).1 my
    replace aux_sym_4537 : x ∈ Submodule.span ℚ _ := core.2 ((aux_eq_lem_1324 (τ := τ)).le aux_sym_4537)
    clear my
    induction aux_sym_4537 using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, aux_sym_490⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (aux_eq_lem_1324 (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [aux_sym_1428, aux_sym_1428]; rfl,
        le_of_matrix_card_lem aux_sym_6691 (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) aux_sym_8407 aux_sym_2906⟩
      exact_mod_cast aux_sym_490 i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul aux_sym_4386 aux_sym_4386)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans h_step_20990)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ aux_sym_9569 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans aux_sym_9215)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left aux_sym_4386 _))
    exact_mod_cast this
