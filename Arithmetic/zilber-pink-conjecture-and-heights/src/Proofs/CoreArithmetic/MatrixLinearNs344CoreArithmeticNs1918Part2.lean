module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def CoreArithmeticNs1918 (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop := ∀ j, (P j).matrixLinearDef_58 f ≤ P (j - n)

namespace CoreArithmeticNs1918
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem mono (anti : Antitone P) (h : CoreArithmeticNs1918 P m f) (hmn : m ≤ n) : CoreArithmeticNs1918 P n f :=
  fun j => (h j).trans (anti (by omega))

theorem mvpoly_poly_eq_lem : CoreArithmeticNs1918 P 0 1 := fun j => by rw [(P j).matrix_linear_eq_lem_11784, Nat.cast_zero, sub_zero]

theorem mvpoly_poly_eq_lem_20 : CoreArithmeticNs1918 P n 0 := fun j => (P j).matrix_linear_le_lem_1668.trans_le bot_le

theorem add (hf : CoreArithmeticNs1918 P n f) (hg : CoreArithmeticNs1918 P n g) : CoreArithmeticNs1918 P n (f + g) :=
  fun j => ((P j).submodule_matrix_le_lem_6 f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : CoreArithmeticNs1918 P n f) : CoreArithmeticNs1918 P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : CoreArithmeticNs1918 P m f) (hg : CoreArithmeticNs1918 P n g) : CoreArithmeticNs1918 P (m + n) (f * g) := fun j => by
  rw [(P j).matrix_linear_eq_lem_2128, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 f (hg j)).trans (hf (j - n))
end CoreArithmeticNs1918

variable (G : CoreArithmeticNs506 M) {P : ℤ → M.Sub Unit}

theorem sum_mem_lem_98 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (f a))) :
    CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (∑ a ∈ s, f a)) := by
  have h0 : G.polynomial_rings_eq_lem_74 0 = 0 := by simpa using G.convex_measure_eq_lem_6316 0 0
  exact Finset.sum_induction f (fun g => CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 g))
    (fun a b ha hb => G.convex_measure_eq_lem_2044 a b ▸ ha.add hb) (h0 ▸ CoreArithmeticNs1918.mvpoly_poly_eq_lem_20) h

theorem core_arithmetic_eq_lem_25258 (a b : ℤ) : convexMeasureDef_578 K a b 0 = 1 :=
  funext fun i => by delta convexMeasureDef_578; simp

theorem matrix_linear_eq_lem_4598 (n : ℕ) : convexMeasureDef_578 K (-1) 0 (n + 1) = convexMeasureDef_578 K (-1) (-1) n + convexMeasureDef_578 K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta convexMeasureDef_578
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem sum_mem_lem_1448 (n : ℕ) : convexMeasureDef_578 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), convexMeasureDef_578 K 1 1 a * convexMeasureDef_578 K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta convexMeasureDef_578
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem core_arithmetic_prop_lem_2184 (anti : Antitone P) (h : ∀ n, CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n))) (n : ℕ) :
    CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) := by
  cases n with
  | zero => rw [core_arithmetic_eq_lem_25258, G.convex_measure_eq_lem_1564]; exact CoreArithmeticNs1918.mvpoly_poly_eq_lem
  | succ n => rw [matrix_linear_eq_lem_4598, G.convex_measure_eq_lem_2044]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem core_arithmetic_prop_lem_390 (h : ∀ n, CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n))) (n : ℕ) :
    CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [core_arithmetic_eq_lem_25258, G.convex_measure_eq_lem_1564]; exact CoreArithmeticNs1918.mvpoly_poly_eq_lem
    | succ n =>
      rw [sum_mem_lem_1448, G.convex_measure_eq_lem_6316]
      refine CoreArithmeticNs1918.smul _ (sum_mem_lem_98 G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.convex_measure_eq_lem_974] at this

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
