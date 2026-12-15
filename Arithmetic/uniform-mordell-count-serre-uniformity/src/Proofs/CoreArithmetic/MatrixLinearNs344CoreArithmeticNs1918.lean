module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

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

theorem mvpoly_poly_eq_lem : CoreArithmeticNs1918 P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx

theorem mvpoly_poly_eq_lem_20 : CoreArithmeticNs1918 P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem

theorem add (hf : CoreArithmeticNs1918 P n f) (hg : CoreArithmeticNs1918 P n g) : CoreArithmeticNs1918 P n (f + g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)

theorem smul (c : K) (hf : CoreArithmeticNs1918 P n f) : CoreArithmeticNs1918 P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : CoreArithmeticNs1918 P m f) (hg : CoreArithmeticNs1918 P n g) : CoreArithmeticNs1918 P (m + n) (f * g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j - n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j - n - m = j - (m + n : ℕ) by push_cast; ring] at this
end CoreArithmeticNs1918

variable (G : CoreArithmeticNs506 M) {P : ℤ → M.Sub Unit}

theorem sum_mem_lem_98 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (f a))) :
    CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.convex_measure_eq_lem_2044]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.convex_measure_eq_lem_6316, zero_smul]; exact CoreArithmeticNs1918.mvpoly_poly_eq_lem_20

theorem core_arithmetic_eq_lem_25258 (a b : ℤ) : convexMeasureDef_578 K a b 0 = 1 := by
  funext i; simp [convexMeasureDef_578]

theorem matrix_linear_eq_lem_4598 (n : ℕ) : convexMeasureDef_578 K (-1) 0 (n + 1) = convexMeasureDef_578 K (-1) (-1) n + convexMeasureDef_578 K (-1) (-1) (n + 1) := by
  funext i
  simp only [convexMeasureDef_578, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem sum_mem_lem_1448 (n : ℕ) : convexMeasureDef_578 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), convexMeasureDef_578 K 1 1 a * convexMeasureDef_578 K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [convexMeasureDef_578, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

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
      refine (sum_mem_lem_98 G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.convex_measure_eq_lem_974] at this

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
