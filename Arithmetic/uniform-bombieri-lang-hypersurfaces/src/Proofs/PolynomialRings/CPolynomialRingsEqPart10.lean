import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556
import Proofs.ArtinGalois.UniformBoundsSubmodule248
set_option autoImplicit false

namespace UniformPoints2.MatrixLinearNs2406.C
open UniformBounds Set MatrixLinearNs2160.MatrixLinearNs718.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem polynomial_rings_eq_of_val_lem_6 (h : MatrixLinearNs556 D μ m w g) {a : K} (l : ∀ O, MatrixLinearRingNs4 k O → O.valuation a * w O ≤ w' O) : MatrixLinearNs556 D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem matrixLinearDef_936 : MatrixLinearNs556 D μ 0 (fun _ => 1) 1 := fun O _ π _ => core_arithmetic_eq_zero_lem_680.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), MatrixLinearNs556 D μ m (fun _ => 1) (g * a)) :
    MatrixLinearNs556 D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := val_exists_lem_122 y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (matrix_linear_eq_lem_10120 : IsSubmoduleIffPred4) (f : ArtinGaloisNs1316 z D)
include matrix_linear_eq_lem_10120 f

theorem polynomial_rings_eq_lem_1854 {m' : ℕ} {g' : K} (h : MatrixLinearNs556 D μ m w g) (h' : MatrixLinearNs556 D μ m' w' g') : MatrixLinearNs556 D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((matrix_linear_eq_lem_10120 k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem card_abs_exists_lem_12 (h : MatrixLinearNs556 D μ m w g) (n : ℕ) : MatrixLinearNs556 D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using matrixLinearDef_936
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using polynomial_rings_eq_lem_1854 matrix_linear_eq_lem_10120 f ih h

theorem matrix_linear_mem_lem_8 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_exists_lem_172 : IsCardValIffPred) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : MatrixLinearNs556 D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, MatrixLinearNs556 D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := matrixLinearDef_1116 k K f.fg σ y tb
  have := polynomial_rings_eq_lem_1854 matrix_linear_eq_lem_10120 f (card_abs_exists_lem_12 matrix_linear_eq_lem_10120 f h (2 * Fintype.card σ)) ((matrix_linear_eq_lem_10120 k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (IsDerivExistsPred14 D y) fun O o => ((val_exists_lem_172 k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), polynomial_rings_eq_of_val_lem_6 this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (val_le_lem_114 y O).ne', one_pow]⟩

theorem den (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : MatrixLinearNs556 D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), MatrixLinearNs556 D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := core_arithmetic_eq_of_matrix_lem_476 k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ polynomial_rings_eq_of_val_lem_6 (card_abs_exists_lem_12 matrix_linear_eq_lem_10120 f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (val_le_lem_114 y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (artin_galois_le_lem_100 x O), val_le_lem_190 x O i]

end UniformPoints2.MatrixLinearNs2406.C
