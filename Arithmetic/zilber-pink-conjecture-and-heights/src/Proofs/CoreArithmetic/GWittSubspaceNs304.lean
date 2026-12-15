import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.CoreArithmetic.KSumEq62

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.H.G
open PureShimura PureShimura.H PureShimura.MatrixLinearNs1216 Matrix PureShimuraBounds.K
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314)
variable {s : Sc} {i j n : ℕ} {D : PolynomialRingsNs280}
def WittSubspaceNs304 (s : Sc) (j : ℕ) (P : ℕ → Prop) : Prop := ∃ c, CoreArithmeticNs1070 s c j ∧ P c
def coreArithmeticDef_526 (D : PolynomialRingsNs280) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : MatrixStruct20 => h D
def coreArithmeticDef_2480 (D : PolynomialRingsNs280) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsLinIndepExistsPred6 => h D
def coreArithmeticDef_2090 (D : PolynomialRingsNs280) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : H.CardStruct106 => h D
def coreArithmeticDef_1576 (D : PolynomialRingsNs280) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsDiffExistsPred6 => h D
def coreArithmeticDef_1652 (D : PolynomialRingsNs280) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsExistsPred428 => h D
def coreArithmeticDef_2256 (n : ℕ) := ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs2372.ComplexAnalyticNs108.LinIndepSubmoduleAbsStruct => h (Fin n × Fin n)
theorem suppCoeffSumDef_2 (s : Sc) (K : ℝ) (a k : ℕ) [h : CoreArithmeticNs1070 s (a + k) i] (e : K ≤ a := by push_cast; rfl) :
    WittSubspaceNs304 s i fun c => ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := ⟨_, h, witt_subspace_eq_of_mvpoly_poly_lem e k⟩
structure Z (s : Sc) (D : PolynomialRingsNs280) : Prop extends CombinatoricsGraphNs140 D s.R where
  tensorKronecker : AbelianHeightsNs314 s.R (matrix_linear_mem_lem_2370 D.L ℝ) ∧ AbelianHeightsNs314 s.R (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹
  IsNormNormLePred : AbelianHeightsNs314 s.R (matrix_linear_mem_lem_2370 D.L ℂ) ∧ AbelianHeightsNs314 s.R (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹
  w : AbelianHeightsNs314 s.R (submoduleDef_244 ((matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate))
  dt : CoreArithmeticNs1070 s (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs 0
theorem Z.polynomial_rings_eq_lem_2 (z : Z s D) : CoreArithmeticNs1070 s D.n 0 := ⟨z.sz.1⟩
theorem matrix_linear_le_lem_2088 {a b c : ℕ} (p : a ≤ s.convex_measure_le_lem_54 j) (q : b ≤ s.convex_measure_le_lem_54 j) (r : c ≤ s.convex_measure_le_lem_54 j) : a + (b + c) ≤ s.convex_measure_le_lem_54 (j + 1) :=
  le_trans (by omega) (absDef s (3 * s.convex_measure_le_lem_54 j) _)
section
variable {X K : Type} [NormedField K] {w : X → ℝ → Prop} {m : X → ℝ} {M M' : X → CoreArithmeticNs1920 n K}
variable (s w m) in
def CoreArithmeticNs2626 (j : ℕ) (M : X → CoreArithmeticNs1920 n K) : Prop := MatrixLinearNs1840 w m (s.convex_measure_le_lem_54 j) M
theorem CoreArithmeticNs2626.up (h : CoreArithmeticNs2626 s w m i M) (j : ℕ) (l : i ≤ j := by omega) : CoreArithmeticNs2626 s w m j M := MatrixLinearNs1840.up h (s.up l)
theorem CoreArithmeticNs2626.core_arithmetic_mem_lem_6 [CoreArithmeticNs1070 s n 0] (h : CoreArithmeticNs2626 s w 1 i M) (k : CoreArithmeticNs2626 s w m j M') : CoreArithmeticNs2626 s w m (max i j + 1) fun x => M x * M' x :=
  (MatrixLinearNs1840.core_arithmetic_mem_lem_6 h k).up (matrix_linear_le_lem_2088 (absDef s n _) s.up s.up)
theorem CoreArithmeticNs2626.r [CoreArithmeticNs1070 s n 0] (h : CoreArithmeticNs2626 s w m i M) (k : CoreArithmeticNs2626 s w 1 j M') : CoreArithmeticNs2626 s w m (max i j + 1) fun x => M x * M' x :=
  (MatrixLinearNs1840.r h k).up (matrix_linear_le_lem_2088 (absDef s n _) s.up s.up)
theorem CoreArithmeticNs2626.add (h : CoreArithmeticNs2626 s w m i M) (k : CoreArithmeticNs2626 s w m j M') : CoreArithmeticNs2626 s w m (max i j + 1) fun x => M x + M' x :=
  (MatrixLinearNs1840.add h k).up (matrix_linear_le_lem_2088 (absDef s 2 _) s.up s.up)
theorem CoreArithmeticNs2626.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs2626 s w m i M) (k : CoreArithmeticNs2626 s w m j M') : CoreArithmeticNs2626 s w m (max i j + 1) fun x => M x - M' x :=
  (MatrixLinearNs1840.core_arithmetic_prop_lem_12 h k).up (matrix_linear_le_lem_2088 (absDef s 2 _) s.up s.up)
theorem CoreArithmeticNs2626.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs2626 s w m i M) : CoreArithmeticNs2626 s w m i fun x => -M x := MatrixLinearNs1840.mvpoly_poly_eq_lem_14 h
theorem CoreArithmeticNs2626.mvpoly_poly_eq_lem_4 (h : CoreArithmeticNs2626 s w m i M) : CoreArithmeticNs2626 s w m i fun x => (M x)ᵀ := MatrixLinearNs1840.mvpoly_poly_eq_lem_4 h
theorem CoreArithmeticNs2626.smul (h : CoreArithmeticNs2626 s w m i M) (r : K) (e : ‖r‖ ≤ (2 : ℕ) := by norm_num) : CoreArithmeticNs2626 s w m (i + 1) fun x => r • M x :=
  (MatrixLinearNs1840.smul r e h).up (absDef s _ _)
theorem CoreArithmeticNs2626.const {C : CoreArithmeticNs1920 n K} (h : AbelianHeightsNs314 s.R C) : CoreArithmeticNs2626 s w 1 0 fun _ => C := MatrixLinearNs1840.const h
theorem CoreArithmeticNs2626.mvpoly_poly_eq_lem : CoreArithmeticNs2626 s w 1 0 fun _ => (1 : CoreArithmeticNs1920 n K) := MatrixLinearNs1840.mvpoly_poly_eq_lem.up (Nat.zero_le _)
theorem CoreArithmeticNs2626.polynomialRingsDef_42 (h : ∀ x B, w x B → AbelianHeightsNs314 B (M x)) : CoreArithmeticNs2626 s w 1 0 M := (MatrixLinearNs1840.polynomialRingsDef_42 h).up (absDef s 1 _)
theorem CoreArithmeticNs2626.wt (h : ∀ x B, w x B → AbelianHeightsNs314 (m x) (M x)) : CoreArithmeticNs2626 s w m 0 M := (MatrixLinearNs1840.wt h).up (Nat.zero_le _)
theorem CoreArithmeticNs2626.matrix_linear_eventually_lem_2 (z : Z s D) {v : X → IsPolynomialRingsEqPred490 D.n K} (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ s.R ∨ ‖v x‖ ≤ B) :
    CoreArithmeticNs2626 s w 1 3 fun x => ad D.L K (v x) :=
  have := z.polynomial_rings_eq_lem_2
  have r : (1 : ℝ) ≤ s.R := Nat.one_le_cast.2 (absDef s 1 0)
  (MatrixLinearNs1840.matrix_linear_eventually_lem_2 z.sz s.R fun x B b p => (h x B b p).elim (·.trans (by nlinarith)) (·.trans (by nlinarith))).up
    (absDef s (D.n * (s.convex_measure_le_lem_54 0 * s.convex_measure_le_lem_54 0) + 1) 3)
end
end PureShimuraBounds.H.G
