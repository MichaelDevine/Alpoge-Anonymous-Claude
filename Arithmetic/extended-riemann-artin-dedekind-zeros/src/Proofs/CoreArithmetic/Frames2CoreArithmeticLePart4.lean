module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

private theorem core_arithmetic_le_lem_3692 (lim : CoreArithmeticNs2248) {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, MatrixLinearExpansionNs x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem core_arithmetic_prop_of_prime_lem_38 {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : MatrixLinearExpansionNs x y c) : MatrixLinearExpansionNs (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrix_eq_lem_2976 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (WittSubspaceNs46 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittSubspaceNs46 p)) α l).coeff 0) = fun α => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem core_arithmetic_eq_lem_16066 : IsWittSubspaceEqPred638 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b IsConvexMeasureExistsPred82 hw => ?_, fun {A σ} _ _ _ Z w t a IsConvexMeasureExistsPred82 hw => ?_⟩
  · obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] IsConvexMeasureExistsPred82 hw
      fun _ => matrix_eq_lem_2976
    refine core_arithmetic_le_lem_3692 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := sum_ne_zero_of_abs_lem ε hε
    have n0 := hN 0
    have n1 := hN 1
    have polynomial_rings_not_lem_24 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 polynomial_rings_not_lem_24
    rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_lem_1150] at polynomial_rings_not_lem_24
    have := polynomial_rings_not_lem_24.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, sum_ne_zero_of_abs_lem⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] IsConvexMeasureExistsPred82 hw
      fun _ => matrix_eq_lem_2976
    refine core_arithmetic_le_lem_3692 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := sum_ne_zero_of_abs_lem ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [artin_galois_eq_lem_1890, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064] at n1
    have := n1.symm.trans (core_arithmetic_prop_of_prime_lem_38 t n0)
    exact this.mono (by nlinarith)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
