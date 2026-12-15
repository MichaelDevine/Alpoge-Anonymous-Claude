module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLe

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def coreArithmeticDef_804 (s : ℤ → M.Sub Unit) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := sum_eq_of_has_deriv_lem fun i : Fin n => s (N - i)

theorem matrix_linear_mem_lem_464 {s : ℤ → M.Sub Unit} {n : ℕ} {N : ℤ} {x : Fin n → M.W} :
    x ∈ (coreArithmeticDef_804 s n N).1 ↔ ∀ i : Fin n, x i ∈ (s (N - i)).linearRecurrenceDef := matrix_linear_iff_lem_502 _ x

theorem matrix_linear_le_lem_1770 {s s' : ℤ → M.Sub Unit} {n : ℕ} {N N' : ℤ} (h : ∀ i : ℕ, s (N - i) ≤ s' (N' - i)) :
    coreArithmeticDef_804 s n N ≤ coreArithmeticDef_804 s' n N' := convex_measure_le_lem_480 fun i => h i

theorem matrix_linear_le_lem_844 {s : ℤ → M.Sub Unit} (hs : Antitone s) (n : ℕ) (N : ℤ) : coreArithmeticDef_804 s n (N + 1) ≤ coreArithmeticDef_804 s n N :=
  matrix_linear_le_lem_1770 fun _ => hs (by omega)

theorem matrix_linear_eq_lem_5870 (z : M.F) (R : ℕ) : matrixDef_52 z R = coreArithmeticDef_804 (matrix_linear_le_lem_32 z) (2 * R) R := by
  simp only [matrixDef_52, coreArithmeticDef_804, matrix_linear_le_lem_32, Int.cast_sub, Int.cast_natCast]

theorem matrix_linear_eq_lem_1976 {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction M.W (matrixCoeffDef_6 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [matrix_sum_iff_lem_12, matrixCoeffDef_6]
  · simp [matrix_sum_iff_lem_12, matrixCoeffDef_6, coeff_X_pow, Fin.val_inj]

theorem matrix_linear_eq_lem_8420 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction M.W (trunc K q q') x = fun i => x (Fin.castLE h i) :=
  matrix_linear_eq_of_matrix_lem_370 (Fin.castLE h) _ (fun k => by simp) (fun k i hi => ite_eq_right fun e => hi (Fin.ext e.symm)) x

theorem matrix_eq_lem_434 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction M.W (artinGaloisDef_50 K e j) x () = x j :=
  congrFun (matrix_linear_eq_of_matrix_lem_370 (fun _ => j) _ (fun k => by simp)
    (fun k i hi => ite_eq_right fun e => hi (Fin.ext e)) x) ()

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : MatrixLinearNs1896 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def coeffSumDef_2 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g n ⊓ coreArithmeticDef_804 s n N

theorem det_iff_lem_12 : coeffSumDef_2 𝔟 s g n N ≤ coreArithmeticDef_804 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem matrix_linear_iff_lem_418 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1)).1 ↔ x ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g n).1 := by
  rw [← matrix_linear_eq_lem_1976, ← matrix_linear_iff_of_matrix_lem, 𝔟.convex_measure_le_lem_2844 hg]

theorem matrix_linear_eq_lem_2662 (h : s (N + 1) = ⊥) :
    coeffSumDef_2 𝔟 s g (n + 1) (N + 1) = (coeffSumDef_2 𝔟 s g n N).map (matrixCoeffDef_6 (X ^ 1) n (n + 1)) := by
  have idx : ∀ i : Fin n, N + 1 - (i.succ : ℕ) = N - i := fun i => by simp
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · have h₀ : y 0 = 0 := by simpa [h, matrix_iff_lem_126] using matrix_linear_mem_lem_464.1 hy.2 0
    have e : (Fin.cons 0 (Fin.tail y) : Fin (n + 1) → M.W) = y := by rw [← h₀, Fin.cons_self_tail]
    refine ⟨Fin.tail y, ⟨(matrix_linear_iff_lem_418 𝔟 hg).1 (e.symm ▸ hy.1), matrix_linear_mem_lem_464.2 fun i => ?_⟩, (matrix_linear_eq_lem_1976 _).trans e⟩
    rw [← idx]
    exact matrix_linear_mem_lem_464.1 hy.2 i.succ
  · rintro ⟨x, hx, rfl⟩
    rw [matrix_linear_eq_lem_1976]
    refine ⟨(matrix_linear_iff_lem_418 𝔟 hg).2 hx.1, matrix_linear_mem_lem_464.2 fun i => Fin.cases (Submodule.zero_mem _) (fun i => ?_) i⟩
    rw [idx]
    exact matrix_linear_mem_lem_464.1 hx.2 i

theorem matrix_linear_eq_lem_9474 (h : s (N - n) = ⊤) :
    (coeffSumDef_2 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = coeffSumDef_2 𝔟 s g n N := by
  have e : coreArithmeticDef_804 s (n + 1) N = (coreArithmeticDef_804 s n N).tensorLiouvilleDef_10 (trunc K n (n + 1)) := Sub.ext fun x => by
    rw [matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_8420 n.le_succ, matrix_linear_mem_lem_464, matrix_linear_mem_lem_464, Fin.forall_fin_succ']
    simp only [Fin.val_last, h, matrix_linear_iff_lem_564, and_true]
    rfl
  rw [coeffSumDef_2, e, submodule_matrix_eq_lem_14, 𝔟.convex_measure_eq_lem_1282 hg n.le_succ, coeffSumDef_2]

theorem matrix_linear_eq_lem_11450 (h : s (N + 1) = ⊥) : ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) (N + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g n N) := by
  rw [matrix_linear_eq_lem_2662 𝔟 s hg h, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixCoeffDef_6 (X ^ 1) n (n + 1)) (coeffSumDef_2 𝔟 s g n N),
    matrix_linear_prop_of_nat_deg_lem_2 (by simp) n 1 (by simp), inf_bot_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_linear_le_lem_2416 (h : s (N - n) = ⊤) : ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) N) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g n N) + 𝔟.artinGaloisDef_56 := by
  have ker : Sub.tensorLiouvilleDef_10 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ coreArithmeticDef_804 s (n + 1) N := fun x hx => by
    rw [matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_8420 n.le_succ, submodule_iff_lem_2] at hx
    refine matrix_linear_mem_lem_464.2 fun i => Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.val_last, h, matrix_linear_iff_lem_564]
    · exact (show x i.castSucc = 0 from congrFun hx i) ▸ Submodule.zero_mem _
  have h₁ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K n (n + 1)) (coeffSumDef_2 𝔟 s g (n + 1) N)
  have h₂ := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K n (n + 1)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1))
  rw [matrix_linear_eq_lem_9474 𝔟 s hg h, coeffSumDef_2, inf_assoc, inf_eq_right.2 ker] at h₁
  rw [𝔟.convex_measure_eq_lem_1282 hg n.le_succ, 𝔟.convex_measure_eq_lem_3672 hg, 𝔟.convex_measure_eq_lem_3672 hg] at h₂
  push_cast at h₂
  rw [coeffSumDef_2]
  linarith

theorem matrix_linear_eq_lem_13236 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) (N + 1)) = 𝔟.artinGaloisDef_56 := by
  rw [matrix_linear_eq_lem_11450 𝔟 s hg h₀, matrix_linear_le_lem_2416 𝔟 s hg h₁, add_sub_cancel_left]

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
