import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace TorsionPoints.P.CoreArithmeticNs2628
open Matrix
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 ConvexMeasureNs1494)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrix_abs_le_lem_6 {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : IsAbsPropPred2 R a i k = (a i k : R) := rfl
theorem abs_le_of_matrix_lem_44 {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem abs_le_of_matrix_lem_26 {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem abs_mem_of_submodule_matrix_lem (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = IsAbsPropPred2 ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : ConvexMeasurePermNs Z {a | IsAbsPropPred2 ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = IsAbsPropPred2 ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = IsAbsPropPred2 ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have IsProdLePred14 := fun i => (hf i).1
  choose z complexAnalyticDef_58 combinatoricsGraphDef_40 using fun i => (hf i).2
  have k : IsAbsPropPred2 ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, complexAnalyticDef_58, matrix_abs_le_lem_6, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show IsAbsPropPred2 ℚ (z l) ∈ W from complexAnalyticDef_58 l ▸ IsProdLePred14 l, fun i j => (combinatoricsGraphDef_40 l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show IsAbsPropPred2 ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (IsProdLePred14 l)
  have : |IsAbsPropPred2 ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, complexAnalyticDef_58, matrix_abs_le_lem_6, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast combinatoricsGraphDef_40 l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [matrix_abs_le_lem_6] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : IsAbsPropPred2 ℝ a * j = j' * IsAbsPropPred2 ℝ a) (h : MatrixLinearNs92 1 (WittSubspaceNs1120.matrixMatrixDef_216 j') E) : MatrixLinearNs92 1 (WittSubspaceNs1120.matrixMatrixDef_216 j) (aᵀ * E * a) := by
  obtain ⟨combinatoricsGraphDef_306, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : IsAbsPropPred2 ℝ a' * IsAbsPropPred2 ℝ a = (δ : ℝ) • 1 := by
    rw [← matrix_eq_lem_372, e]
    ext i k
    rw [matrix_abs_le_lem_6, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [WittSubspaceNs1120.matrixMatrixDef_216]⟩
  · have : IsAbsPropPred2 ℝ a' * IsAbsPropPred2 ℝ a * (j * j) = IsAbsPropPred2 ℝ a' * IsAbsPropPred2 ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from combinatoricsGraphDef_306]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := IsAbsPropPred2 ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (IsAbsPropPred2 ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * IsAbsPropPred2 ℝ E) * _ = jᵀ * IsAbsPropPred2 ℝ (aᵀ * E * a)
    rw [matrix_eq_lem_372, matrix_eq_lem_372, conjTranspose_eq_transpose_of_trivial, show IsAbsPropPred2 ℝ aᵀ = (IsAbsPropPred2 ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : ArtinGaloisNs1088 h}
theorem matrix_linear_eq_lem_3952 (m : τ ∈ absDef_314 h) : (-artinGaloisDef_132 τ)ᵀ * IsAbsPropPred2 ℝ (-J (Fin h) ℤ) = MatrixLinearNs2372.matrixMatrixDef_250 τ := by
  have : IsAbsPropPred2 ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [matrix_eq_lem_2754, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 h).1 τ m).2.1
theorem deriv_eq_lem_828 (m : τ ∈ absDef_314 h) : MatrixLinearNs92 1 (WittSubspaceNs1120.matrixMatrixDef_216 (-artinGaloisDef_132 τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (artinGaloisDef_132 τ) (artinGaloisDef_132 τ)).trans ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (matrix_linear_eq_lem_3952 m)).mpr ((MatrixLinearNs2372.matrix_linear_eq_lem_7998 h).1 τ m).2.2.1⟩, fun s => by simp [WittSubspaceNs1120.matrixMatrixDef_216]⟩
theorem submodule_abs_le_lem_4 : submoduleMatrixAbsDef (-artinGaloisDef_132 τ) = MatrixLinearNs2372.submoduleDef_14 τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (MatrixLinearNs2372.matrixLinearDef_666 𝔥) (x := artinGaloisDef_132 τ))
theorem abs_le_lem_172 (i k : artinGaloisDef_1040 h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem matrix_linear_exists_lem_1464 (k R X : ℕ) : R ≤ tensorPower k R X :=
  (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end TorsionPoints.P.CoreArithmeticNs2628

open Matrix TorsionPoints.P.CoreArithmeticNs2628 Fintype in
theorem TorsionPoints.P.matrix_linear_eq_lem_5466 (red : TorsionPoints.IsArtinGaloisExistsPred504) (matrix_linear_iff_of_submodule_lem_24 : TorsionPoints.MatrixStruct20) (ExpStruct28 : TorsionPoints.IsCardExistsPred134) (gen : TorsionPoints.PolynomialRingsNs1888) (hpr : TorsionPoints.MatrixStruct88) (num : TorsionPoints.CoreArithmeticNs938) : TorsionPoints.MatrixStruct14 := by
  intro ι _ _ h R X τ j ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, sc⟩ ⟨a, b, poly_prop_of_coeff_lem_4, derivMvpolyPolyDef_2, norm_exists_lem_166⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (MatrixLinearNs2372.artinGaloisDef_1040 h) = h + h := by simp
  have c1 : card ι ≤ card (MatrixLinearNs2372.artinGaloisDef_1040 h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← poly_prop_of_coeff_lem_4]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, core_arithmetic_le_lem_4728, wt⟩ := red Unit ι (.matrixMatrixDef_216 j) 1 ⟨_, pull one_pos (poly_prop_of_coeff_lem_4.trans (one_smul _ _).symm) derivMvpolyPolyDef_2 (deriv_eq_lem_828 m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : IsAbsPropPred2 ℝ γ.1 * j₁ = j * IsAbsPropPred2 ℝ γ.1 := g1.1
  replace g2 : IsAbsPropPred2 ℝ γ⁻¹.1 * j = j₁ * IsAbsPropPred2 ℝ γ⁻¹.1 := g2.1
  have prop_fld_164 : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, poly_prop_of_coeff_lem_4, Matrix.one_mul, Units.inv_mul]
  have h_step_hyp_35404 : IsAbsPropPred2 ℝ (a * γ.1) * j₁ = -MatrixLinearNs2372.artinGaloisDef_132 τ * IsAbsPropPred2 ℝ (a * γ.1) := by rw [matrix_eq_lem_372, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, derivMvpolyPolyDef_2, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (matrix_linear_iff_of_submodule_lem_24 ι h R X τ j₁ matrix_linear_mem_of_mvpoly_poly_lem_134 hR ⟨_, _, prop_fld_164, h_step_hyp_35404, by
    rw [matrix_eq_lem_372, Matrix.mul_assoc, norm_exists_lem_166, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have abelianHeightsDef_526 : (0 : ℝ) < MatrixLinearNs2372.N.zmodZmodDef h := Nat.cast_pos.2 (MatrixLinearNs2372.N.abelian_heights_lt_lem_88 h)
  obtain ⟨c', IsSumEqPred54, c0, witt_subspace_eq_lem_3180⟩ := MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 h (1 / MatrixLinearNs2372.N.zmodZmodDef h) (one_div_pos.2 abelianHeightsDef_526) R matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have linear_recurrence_eq_lem_96 : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min linear_recurrence_eq_lem_96 c0
  have witt_subspace_le_lem_560 := (witt_subspace_eq_lem_3180 τ core.1).1
  rw [← matrix_linear_eq_lem_3952 m] at witt_subspace_le_lem_560
  have artinGaloisDef_1418 : (card ι + 1).factorial ≤ CoreArithmeticNs1418.E 2 R :=
    CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 (CoreArithmeticNs1418.Le.add (CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by omega)) CoreArithmeticNs1418.Le.abelian_heights_le_lem_14)))
  have matrix_linear_le_lem_2338 := ExpStruct28 Unit ι (MatrixLinearNs2372.artinGaloisDef_1040 h) (.matrixMatrixDef_216 j₁) (.matrixMatrixDef_216 (-MatrixLinearNs2372.artinGaloisDef_132 τ)) (CoreArithmeticNs1418.E 2 R) N _ 1 E₁ _ w _ ⊥ (matrix_linear_mem_of_mvpoly_poly_lem_134.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 artinGaloisDef_1418
      · exact IsSumEqPred54) core_arithmetic_le_lem_4728 (deriv_eq_lem_828 m) ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 ι ι _ _ _ linear_recurrence_eq_lem_96 wt).1 _ m0 (min_le_left _ _))
    ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ ι _ _ _ c0 witt_subspace_le_lem_560).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, IsMvpolyPolyCardExistsPred10⟩ := gen ι (MatrixLinearNs2372.artinGaloisDef_1040 h) R _ _ matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) matrix_linear_le_lem_2338
    ⟨a * γ.1, ⟨h_step_hyp_35404, fun s _ => by simp [WittSubspaceNs1120.matrixMatrixDef_216]⟩, 1, one_pos, _, prop_fld_164.trans (one_smul _ _).symm⟩
  have sumDef_200 : tensorPower 1 R (tensorPower 12 (CoreArithmeticNs1418.E 2 R) N) ≤ tensorPower 16 R X := num.1 1 15 16 R _ X matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) (by
    rw [tensorPower, CoreArithmeticNs1418.abs_le_lem_1444]
    exact num.1 14 4 15 R N X matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) hN)
  have core_arithmetic_le_lem_1694 := matrix_linear_exists_lem_1464 16 R X
  have y2 := (num.2.1 16 R X matrix_linear_mem_of_mvpoly_poly_lem_134).1
  have h_val_hyp_172 : tensorPower 16 R X ^ 8 ≤ tensorPower 17 R X := ((num.2.1 0 R _ matrix_linear_mem_of_mvpoly_poly_lem_134).2.2 8 (le_trans (by norm_num) matrix_linear_mem_of_mvpoly_poly_lem_134)).2.1.trans (num.1 1 16 17 R _ X matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) le_rfl)
  have IsWittSubspaceLtPred50 : tensorPower 17 R X ^ card ι ≤ tensorPower 24 R X := ((num.2.1 0 R _ matrix_linear_mem_of_mvpoly_poly_lem_134).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) le_rfl)
  have h_eventually_hyp_96 : tensorPower 17 R X ≤ tensorPower 24 R X := num.1 17 0 24 R X X matrix_linear_mem_of_mvpoly_poly_lem_134 (by omega) (by omega) (num.2.1 0 R X matrix_linear_mem_of_mvpoly_poly_lem_134).1
  have mvpoly_poly_eq_lem_1986 : ∀ i k, |a₁ i k| ≤ tensorPower 16 R X := fun i k => (IsMvpolyPolyCardExistsPred10 i k).1.trans (Nat.cast_le.2 sumDef_200)
  have polynomial_rings_eq_lem_4406 : ∀ i k, |a₁' i k| ≤ tensorPower 16 R X := fun i k => (IsMvpolyPolyCardExistsPred10 k i).2.trans (Nat.cast_le.2 sumDef_200)
  generalize tensorPower 16 R X = Y at core_arithmetic_le_lem_1694 y2 h_val_hyp_172 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have MatrixLinearNs1718 : 1 ≤ Y := le_trans (by norm_num) (le_trans matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_le_lem_1694)
  have abelianHeightsDef_244 : card (MatrixLinearNs2372.artinGaloisDef_1040 h) ≤ Y := by omega
  have coreArithmeticDef_1150 : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ tensorPower 17 R X := fun k l => (Nat.pow_le_pow_right MatrixLinearNs1718 l).trans h_val_hyp_172
  have card_ne_zero_lem_14 := abs_le_of_matrix_lem_26 (p := a₁ᵀ) (fun i k => mvpoly_poly_eq_lem_1986 k i) (fun i k => (abs_le_lem_172 i k).trans (Nat.one_le_cast.2 MatrixLinearNs1718)) mvpoly_poly_eq_lem_1986 abelianHeightsDef_244
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (deriv_eq_lem_828 m)).2.1, abs_mem_of_submodule_matrix_lem (submoduleMatrixAbsDef j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans h_eventually_hyp_96) ?_,
    fun i k => (card_ne_zero_lem_14 i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans h_eventually_hyp_96)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) card_ne_zero_lem_14).trans ?_)⟩
  · have H := hpr ι (MatrixLinearNs2372.artinGaloisDef_1040 h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, IsMatrixLinearLePred76, rfl⟩ := (H y).1 my
    replace IsMatrixLinearLePred76 : x ∈ Submodule.span ℚ _ := core.2 ((submodule_abs_le_lem_4 (τ := τ)).le IsMatrixLinearLePred76)
    clear my
    induction IsMatrixLinearLePred76 using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, combinatoricsGraphDef_40⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (submodule_abs_le_lem_4 (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [matrix_eq_lem_372, matrix_eq_lem_372]; rfl,
        abs_le_of_matrix_lem_26 polynomial_rings_eq_lem_4406 (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) mvpoly_poly_eq_lem_1986 abelianHeightsDef_244⟩
      exact_mod_cast combinatoricsGraphDef_40 i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul coreArithmeticDef_1150 coreArithmeticDef_1150)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans h_eventually_hyp_96)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ tensorPower 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans IsWittSubspaceLtPred50)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left coreArithmeticDef_1150 _))
    exact_mod_cast this
