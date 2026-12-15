import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.PolynomialRingsNs736ArtinGalois426
import Proofs.MatrixLinear.PolynomialRingsNs1908CoreArithmeticEq
import Proofs.MatrixLinear.KMatrixLinearEqPart6

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs1908
open PureShimura Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [MatrixLinearNs44 ℝ α] {f : α → ℝ}
class PolynomialRingsNs1260 (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.convex_measure_le_lem_54 j ∧ ∀ i, |p.coeff i| ≤ s.convex_measure_le_lem_54 j
instance polynomial_rings_exists_lem_12 {p : ℤ[X]} [u : PolynomialRingsNs1260 s p i] [h : CoreArithmeticNs226 ℝ s f j] : CoreArithmeticNs226 ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) j := ⟨h.c⟩
  have : CoreArithmeticNs1070 s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, CoreArithmeticNs1070 s (p.coeff k).natAbs i := fun k => .exp_abs_eq_lem (u.h.2 k)
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.polynomial_rings_eq_lem_78 fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance polynomial_rings_eq_lem_24 {G : CoreArithmeticNs1920 n ℤ[X]} [∀ x y, PolynomialRingsNs1260 s (G x y) i] [h : CoreArithmeticNs226 ℝ s f j] : CoreArithmeticNs226 ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .matrixDef h.up.c fun x y => polynomial_rings_exists_lem_12 (p := G x y)
end

variable {D : PolynomialRingsNs280} {R b : ℕ} {F : ℕ → ℕ}
theorem abs_exists_lem_410 (s : ArtinGaloisNs818 D R) : ∃ a : Fin (D.n + 1) → IsPolynomialRingsEqPred490 D.n ℤ, (∀ l, (∃ x ∈ D.X, MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 s.1) 100) (cone_2 D) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 1) (k := 100)).le
  have t := ArtinGaloisNs2270.ad s.1 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 s.1 (j := 101) le_rfl le_rfl) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → IsPolynomialRingsEqPred490 D.n ℤ} {G : Fin (D.n + 1) → CoreArithmeticNs1920 D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, PolynomialRingsNs606.AbelianHeightsNs410 D (a l) R (G l) (q l) (μ l))
include c
theorem core_arithmetic_eq_lem_5778 (s : ArtinGaloisNs818 D R) : MatrixLinearNs1698 (A 150 R) (AbelianHeightsNs16 R G q) := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  have : ∀ l, PolynomialRingsNs1260 (coreArithmeticDef_2880 s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, PolynomialRingsNs1260 (coreArithmeticDef_2880 s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold AbelianHeightsNs16
  exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 s.1) 150
omit c
theorem matrixLinearDef_38 (g : PolynomialRingsNs712 F) (e : artinGaloisDef_426 F) : ConvexMeasureNs2026 (IsCombinatoricsGraphLePred60 F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := abs_exists_lem_410 s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => ComplexAnalyticNs36.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (artin_galois_le_lem_1066 g R (i := 0)))
  have t := core_arithmetic_le_lem_846 g s 13
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 t.1) D 0 := ⟨t⟩
  exact (det_exists_lem_6 c (u := (coreArithmeticDef_2880 t.1).convex_measure_le_lem_54 151) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 t.1 (a := 1) (j := 151) (by omega))
    (core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 t.1) (core_arithmetic_eq_lem_5778 c t) (closed_eventually_lem c sp) (ArtinGaloisNs2270.core_arithmetic_le_lem_2860 (j := 1) (k := 150)).le)
    ((absDef (coreArithmeticDef_2880 t.1) _ 170).trans ((artin_galois_le_lem_1066 g R (j := 170) (k := 40)).trans (artin_galois_le_lem_1132 g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (artin_galois_prop_lem_1860 (J.abs_le_of_mono_lem_12 g (a := 0) (by omega) R) m)⟩

end PureShimuraBounds.PolynomialRingsNs736.PolynomialRingsNs1908
