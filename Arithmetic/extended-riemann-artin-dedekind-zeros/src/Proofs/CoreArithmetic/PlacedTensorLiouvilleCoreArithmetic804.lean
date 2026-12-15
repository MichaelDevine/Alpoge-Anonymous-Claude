module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart2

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
  simp [matrixDef_52, coreArithmeticDef_804, matrix_linear_le_lem_32]

theorem matrix_linear_eq_lem_1976 {n : ℕ} (x : Fin n → M.W) :
    arithmeticAction M.W (matrixCoeffDef_6 (X ^ 1 : K[X]) n (n + 1)) x = (Fin.cons 0 x : Fin (n + 1) → M.W) := by
  funext r
  cases r using Fin.cases <;> simp [matrix_sum_iff_lem_12, matrixCoeffDef_6, ← pow_succ', coeff_X_pow, Fin.val_inj]

theorem matrix_linear_eq_lem_8420 {q q' : ℕ} (h : q ≤ q') (x : Fin q' → M.W) :
    arithmeticAction M.W (trunc K q q') x = fun i => x (Fin.castLE h i) := by
  funext i
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single (Fin.castLE h i)]
  · simp [trunc]
  · intro j _ hj
    simp [trunc, Fin.ext_iff] at hj ⊢
    omega
  · simp

theorem matrix_eq_lem_434 {e : ℕ} (j : Fin e) (x : Fin e → M.W) : arithmeticAction M.W (artinGaloisDef_50 K e j) x () = x j := by
  simp [matrix_sum_iff_lem_12, artinGaloisDef_50, Fin.val_inj]

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : MatrixLinearNs1896 M) (s : ℤ → M.Sub Unit) {n : ℕ} {N : ℤ}

def coeffSumDef_2 (g : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (N : ℤ) : M.Sub (Fin n) := 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g n ⊓ coreArithmeticDef_804 s n N

theorem det_iff_lem_12 : coeffSumDef_2 𝔟 s g n N ≤ coreArithmeticDef_804 s n N := inf_le_right

variable (hg : g.det ≠ 0)
include hg

theorem matrix_linear_iff_lem_418 {x : Fin n → M.W} :
    (Fin.cons 0 x : Fin (n + 1) → M.W) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1)).1 ↔ x ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g n).1 := by
  rw [← 𝔟.convex_measure_le_lem_2844 hg n 1, matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_1976]

theorem matrix_linear_eq_lem_2662 (h : s (N + 1) = ⊥) :
    coeffSumDef_2 𝔟 s g (n + 1) (N + 1) = (coeffSumDef_2 𝔟 s g n N).map (matrixCoeffDef_6 (X ^ 1) n (n + 1)) := by
  refine submodule_iff_lem_212 fun y => ?_
  simp only [coeffSumDef_2, polynomial_rings_iff_lem_6, matrix_linear_iff_lem_16, matrix_linear_mem_lem_464, matrix_linear_eq_lem_1976]
  constructor
  · rintro ⟨hj, hw⟩
    have h' := hw 0
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, h] at h'
    have hy : y = Fin.cons 0 (Fin.tail y) := by
      rw [← show y 0 = 0 from congrFun (submodule_iff_lem_2.1 h') ()]
      exact (Fin.cons_self_tail y).symm
    rw [hy] at hj
    exact ⟨Fin.tail y, ⟨(matrix_linear_iff_lem_418 𝔟 hg).1 hj, fun i => by simpa [Fin.tail] using hw i.succ⟩, hy.symm⟩
  · rintro ⟨x, ⟨hj, hw⟩, rfl⟩
    refine ⟨(matrix_linear_iff_lem_418 𝔟 hg).2 hj, Fin.cases (zero_mem _) fun j => ?_⟩
    simpa using hw j

theorem matrix_linear_eq_lem_9474 (h : s (N - n) = ⊤) :
    (coeffSumDef_2 𝔟 s g (n + 1) N).map (trunc K n (n + 1)) = coeffSumDef_2 𝔟 s g n N := by
  have ht := Nat.le_succ n
  refine submodule_iff_lem_212 fun y => ?_
  rw [polynomial_rings_iff_lem_6]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [coeffSumDef_2, matrix_linear_iff_lem_16, matrix_linear_mem_lem_464] at hx ⊢
    rw [← 𝔟.convex_measure_eq_lem_1282 hg ht, polynomial_rings_iff_lem_6]
    refine ⟨⟨x, hx.1, rfl⟩, fun i => ?_⟩
    rw [matrix_linear_eq_lem_8420 ht]
    exact hx.2 (Fin.castLE ht i)
  · intro hy
    rw [coeffSumDef_2, matrix_linear_iff_lem_16, matrix_linear_mem_lem_464, ← 𝔟.convex_measure_eq_lem_1282 hg ht, polynomial_rings_iff_lem_6] at hy
    obtain ⟨⟨x, hx, rfl⟩, hw⟩ := hy
    refine ⟨x, matrix_linear_iff_lem_16.2 ⟨hx, matrix_linear_mem_lem_464.2 fun i => ?_⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      have := hw j
      rwa [matrix_linear_eq_lem_8420 ht] at this

theorem matrix_linear_eq_lem_11450 (h : s (N + 1) = ⊥) : ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) (N + 1)) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g n N) :=
  by
  have hk : tensorLiouvilleDef_10 (matrixCoeffDef_6 (X ^ 1 : K[X]) n (n + 1)) (⊥ : M.Sub (Fin (n + 1))) = ⊥ := by
    refine submodule_iff_lem_212 fun x => ?_
    simp only [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_linear_eq_lem_1976]
    simp [funext_iff, Fin.forall_fin_succ]
  rw [matrix_linear_eq_lem_2662 𝔟 s hg h, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixCoeffDef_6 (X ^ 1) n (n + 1)) (coeffSumDef_2 𝔟 s g n N), hk, inf_bot_eq,
    ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero]

theorem matrix_linear_le_lem_2416 (h : s (N - n) = ⊤) : ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) N) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g n N) + 𝔟.artinGaloisDef_56 :=
  by
  have ht := Nat.le_succ n
  have hw : tensorLiouvilleDef_10 (trunc K n (n + 1)) (⊥ : M.Sub (Fin n)) ≤ coreArithmeticDef_804 s (n + 1) N := by
    intro x hx
    rw [matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_linear_eq_lem_8420 ht] at hx
    refine matrix_linear_mem_lem_464.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => rw [Fin.val_last, h]; trivial
    | cast j =>
      rw [show x (Fin.castSucc j) = 0 from congrFun hx j]
      exact zero_mem _
  have e2 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K n (n + 1)) (coeffSumDef_2 𝔟 s g (n + 1) N)
  have matrix_linear_eq_lem_9940 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc K n (n + 1)) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1))
  rw [matrix_linear_eq_lem_9474 𝔟 s hg h] at e2
  rw [𝔟.convex_measure_eq_lem_1282 hg ht, 𝔟.convex_measure_eq_lem_3672 hg, 𝔟.convex_measure_eq_lem_3672 hg] at matrix_linear_eq_lem_9940
  simp only [coeffSumDef_2, inf_assoc, inf_eq_right.2 hw] at e2 ⊢
  push_cast at matrix_linear_eq_lem_9940
  linarith

theorem matrix_linear_eq_lem_13236 (h₀ : s (N + 1) = ⊥) (h₁ : s (N - n) = ⊤) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 s g (n + 1) (N + 1)) = 𝔟.artinGaloisDef_56 := by
  rw [matrix_linear_eq_lem_11450 𝔟 s hg h₀, matrix_linear_le_lem_2416 𝔟 s hg h₁]
  ring

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
