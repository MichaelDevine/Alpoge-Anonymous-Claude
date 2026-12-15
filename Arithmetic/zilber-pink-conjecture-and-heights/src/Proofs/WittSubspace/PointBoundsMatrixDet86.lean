import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Proofs.WittSubspace.WittSubspaceNs546WittSubspaceLe
import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section
namespace Arithmetic2.PointBounds
open NumberField Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.RelativeForm.WittSubspaceNs546
open Arithmetic2.RelativeForm (IsIdealNormIdealMatrixExistsPred order)

namespace WittSubspaceNs732
variable {F σ ι ι' : Type} [Field F] [Fintype σ] [DecidableEq σ]

def matrixDetDef_86 (x : ι → F) (v : σ → ι → F) (I : σ → ι) : Matrix σ σ F :=
  Matrix.of fun s t => v s (I t) / x (I t)

theorem det_eq_lem_356 (x : ι → F) (v : σ → ι → F) (I : σ → ι) :
    (matrixDetDef_86 x v I).det = matrixDetDef_4 x v I := rfl

theorem witt_subspace_ne_zero_lem_272 {x : ι → F} {v : σ → ι → F} {I : σ → ι} (hj : matrixDetDef_4 x v I ≠ 0) (t : σ) :
    x (I t) ≠ 0 := by
  intro ht
  apply hj
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s => ?_
  simp [ht]

omit [DecidableEq σ] in
theorem matrix_eq_lem_2836 {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'}
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) {I : σ → ι}
    (hx : ∀ t, x (I t) ≠ 0) (C : Matrix σ σ F) (a t : σ) :
    (C * Matrix.of v') a (f (I t)) / x' (f (I t)) = (C * matrixDetDef_86 x v I) a t := by
  obtain ⟨h1, h2⟩ := hf _ (hx t)
  simp only [Matrix.mul_apply, Matrix.of_apply, matrixDetDef_86, h1, h2, Finset.sum_div, mul_div_assoc]

variable {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'} {I : σ → ι}

theorem det_log_le_of_matrix_lem (w : AbsoluteValue F ℝ) (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l)
    (hj : matrixDetDef_4 x v I ≠ 0) (C : Matrix σ σ F) (hC : C.det ≠ 0) (hb : ∀ a l, w ((C * Matrix.of v') a l / x' l) ≤ 1) :
    Real.log (w (matrixDetDef_4 x v I)) - (Fintype.card σ : ℝ) ^ 2 ≤ -Real.log (w C.det) := by
  set n := Fintype.card σ
  have hM : ∀ a t, w ((C * matrixDetDef_86 x v I) a t) ≤ 1 := fun a t => by
    rw [← matrix_eq_lem_2836 hf (witt_subspace_ne_zero_lem_272 hj) C a t]
    exact hb _ _
  have diff_det_eq_of_matrix_lem_6 := Matrix.det_le hM
  rw [Matrix.det_mul, det_eq_lem_356, one_pow, nsmul_eq_mul, mul_one, map_mul] at diff_det_eq_of_matrix_lem_6
  have hfac : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ Real.exp (n : ℝ) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (n : ℝ)]
      _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]
  have diff_on_diff_exists_lem_8 := (Real.log_le_iff_le_exp (mul_pos (w.pos hC) (w.pos hj))).2 (diff_det_eq_of_matrix_lem_6.trans hfac)
  rw [Real.log_mul (w.pos hC).ne' (w.pos hj).ne'] at diff_on_diff_exists_lem_8
  linarith

open Classical in
theorem det_log_exists_of_fin_place_matrix_lem [NumberField F] (hR : MatrixLinearNs1664.TensorLiouvilleTellNs.CombinatoricsGraphNs708) (w : FinitePlace F)
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) (hj : matrixDetDef_4 x v I ≠ 0) (C : Matrix σ σ F)
    (hC : C.det ≠ 0) (hL : ∀ a, IsIdealNormIdealMatrixExistsPred w x' ((C * Matrix.of v') a)) :
    Real.log (w (matrixDetDef_4 x v I)) - (if ∃ t, w (x (I t)) ≠ 1 then IsFinPlaceIdealNormIdealLtPred w else 0) ≤ -Real.log (w C.det) := by
  have hx := witt_subspace_ne_zero_lem_272 hj
  choose c hc using hL
  set g : σ → F := fun t => (order w (x (I t)) : F)
  set R : ℝ := if ∃ t, w (x (I t)) ≠ 1 then (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 1
  have hA : ∀ a t, w ((C * matrixDetDef_86 x v I - vecMulVec c g) a t) ≤ 1 := fun a t => by
    have h := (hc a).2 (f (I t))
    rwa [matrix_eq_lem_2836 hf hx C a t, (hf _ (hx t)).1] at h
  have hR1 : 1 ≤ R := by
    simp only [R]
    split_ifs
    exacts [Nat.one_le_cast.2 (HeightOneSpectrum.one_lt_absNorm _).le, le_rfl]
  have hg : ∀ a t, w (c a * g t) ≤ R := fun a t => by
    by_cases h : ∃ t, w (x (I t)) ≠ 1
    · simp only [R, h, ↓reduceIte, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) (fin_place_ne_zero_lem_6 w _)).trans (hc a).1
    · have e := ideal_val_ne_zero_of_fin_place_lem w (hx t)
      rw [not_not.1 fun h' => h ⟨t, h'⟩, Real.log_one, eq_comm, neg_eq_zero] at e
      have h0 : g t = 0 := Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (prime_spectrum_fin_place_ideal_ne_zero_lem w).ne'))
      rw [h0, mul_zero, map_zero]
      exact zero_le_one.trans hR1
  set e := Fintype.equivFin σ
  have key := hR F w.1 _ (reindex e e (C * matrixDetDef_86 x v I - vecMulVec c g)) (c ∘ e.symm) (g ∘ e.symm) R
    (FinitePlace.add_le w) hR1 (fun a k => hA _ _) (fun a k => hg _ _)
  have heq : reindex e e (C * matrixDetDef_86 x v I - vecMulVec c g) + vecMulVec (c ∘ e.symm) (g ∘ e.symm) =
      reindex e e (C * matrixDetDef_86 x v I) := by
    ext a k
    simp [vecMulVec_apply]
  rw [heq, det_reindex_self, det_mul, det_eq_lem_356, map_mul] at key
  have diff_on_diff_exists_lem_8 := Real.log_le_log (mul_pos (w.1.pos hC) (w.1.pos hj)) key
  rw [Real.log_mul (w.1.pos hC).ne' (w.1.pos hj).ne'] at diff_on_diff_exists_lem_8
  have hR' : Real.log R = if ∃ t, w (x (I t)) ≠ 1 then IsFinPlaceIdealNormIdealLtPred w else 0 := by
    simp only [R]
    split_ifs
    exacts [rfl, Real.log_one]
  rw [← hR']
  change Real.log (w C.det) + Real.log (w (matrixDetDef_4 x v I)) ≤ _ at diff_on_diff_exists_lem_8
  linarith

end WittSubspaceNs732

open WittSubspaceNs732 Classical in
theorem fin_place_eq_lem_42 : WittSubspaceNs732 := by
  intro hR F σ ι ι' _ _ _ _ _ x v x' v' f a b hf ha hb
  set T : FinitePlace F → ℝ := fun w => Real.log (w (matrixDetDef_4 x v (b w))) -
    if ∃ i, w (x (b w i)) ≠ 1 then IsFinPlaceIdealNormIdealLtPred w else 0 with hT
  have hfin : (Function.support T).Finite :=
    ((Set.finite_iUnion fun I : σ → ι => inf_place_fin_place_supp_ne_zero_lem (matrixDetDef_4 x v I)).union
      (Set.finite_iUnion fun l => inf_place_fin_place_supp_ne_zero_lem (x l))).subset fun w hw => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hnot
      have h2 : ¬ ∃ i, w (x (b w i)) ≠ 1 := fun ⟨i, hi⟩ =>
        hi (Real.eq_one_of_pos_of_log_eq_zero (w.1.pos (witt_subspace_ne_zero_lem_272 (hb w) i)) (hnot.2 _))
      exact hw (by simp only [hT, hnot.1, h2, ↓reduceIte, sub_zero])
  refine ⟨hfin.toFinset, T, fun w => Real.log (w (matrixDetDef_4 x v (a w))) - (Fintype.card σ : ℝ) ^ 2,
    fun w hw => by simpa using hw, ?_, fun C hC =>
      ⟨fun w => det_log_exists_of_fin_place_matrix_lem hR w hf (hb w) C hC, fun w => det_log_le_of_matrix_lem w.1 hf (ha w) C hC⟩⟩
  have hsum : infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b =
      ∑ w : InfinitePlace F, w.mult * Real.log (w (matrixDetDef_4 x v (a w))) + ∑ w ∈ hfin.toFinset, T w := by
    rw [← finsum_eq_sum T hfin, infPlaceFinPlaceDef_4]
    exact congrArg _ (finsum_congr fun w => by simp only [hT, IsFinPlaceIdealNormIdealLtPred]; congr)
  rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end Arithmetic2.PointBounds
