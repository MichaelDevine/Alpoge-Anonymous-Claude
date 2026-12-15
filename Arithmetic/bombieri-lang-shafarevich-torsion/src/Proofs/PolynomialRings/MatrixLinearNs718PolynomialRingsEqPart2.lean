import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182
import Proofs.CoreArithmetic.MatrixLinearNs718ContMatrixAbs
import Proofs.ComplexAnalytic.MatrixLinearNs718ComplexAnalyticEq
import Proofs.MatrixLinear.MatrixLinearNs718AbsSumLe
import Proofs.ComplexAnalytic.MatrixLinearNs718ComplexAnalyticEventually
import Proofs.CoreArithmetic.HCoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs1492MatrixLinearEq

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem polynomial_rings_eq_lem_6064 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : MatrixLinearNs1568 (Fin g) r → k} (h : ComplexAnalyticNs60 ζ D ⊤ y) :
    ComplexAnalyticNs60 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → MatrixLinearNs1568 (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → MatrixLinearNs1568 (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_112 (z : r ≠ 0) {D : ℕ} {y : MatrixLinearNs1568 (Fin g) r → ℂ} (h : ComplexAnalyticNs60 (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (MatrixLinearNs1568 (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ IsAbsExistsPred236 g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (PolynomialRingsNs922.H.sum_prod_eq_of_mvpoly_poly_lem_12 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (polynomial_rings_eq_lem_4394 z x).1 (fun Ω s => (hx (matrixDef_726 r Ω)).symm.trans (CoreArithmeticNs1462.MatrixLinearNs1492.matrix_linear_eq_zero_of_mvpoly_poly_lem_26 (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • matrixDef_726 r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_186 (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (PolynomialRingsNs8 g) + 1) → MatrixLinearNs1568 (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ IsAbsExistsPred236 g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : MatrixLinearNs1568 (Fin g) r → ℂ}
    (p : CoreArithmeticNs1482 (y · ≠ 0)) (h : ComplexAnalyticNs60 (ex (1 / r ^ 2)) D ⊤ y) : y ∈ IsAbsExistsPred236 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := abs_nonempty_lem_2 (g := g)
  have im := fun u (s : u ∈ {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)}) => deriv_inj_prop_lem_2 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)}, combinatoricsGraphDef_36 r u ∈ IsAbsExistsPred236 g r := fun u s => abs_eq_lem_1244 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, polynomial_rings_eq_lem_4420, hI⟩ := CoreArithmeticNs1462.MatrixLinearNs1492.mvpoly_poly_prime_eq_lem_4 o c ⟨u₀, s₀⟩ (diff_analytic_abs_eq_lem (r := r))
  obtain ⟨w, hw⟩ := CoreArithmeticNs1462.MatrixLinearNs1492.mvpoly_poly_eq_zero_of_diff_deriv_lem (diff_analytic_abs_eq_lem u₀ s₀) (im u₀ s₀)
  have a := CoreArithmeticNs1462.MatrixLinearNs1492.core_arithmetic_prop_lem_2 polynomial_rings_eq_lem_4420 D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_62]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => polynomial_rings_eq_zero_of_mvpoly_poly_lem_112 z h k (by
        rw [← abs_eq_lem_1244]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using convex_measure_ne_zero_lem_64 ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine submodule_mem_lem_6 d z ?_ p
  rw [← abs_eq_lem_1244]
  refine complex_analytic_iff_of_mvpoly_poly_lem_6 o c diff_analytic_abs_eq_lem im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, combinatoricsGraphDef_36] using b₂
  · rw [abs_eq_lem_1244] at k ⊢
    refine submodule_mem_lem_6 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem polynomial_rings_ne_zero_of_matrix_lem_4 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : MatrixLinearNs1282 Ω) :
    CoreArithmeticNs1482 fun b : MatrixLinearNs1568 (Fin g) r => CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) ≠ 0 := convex_measure_ne_zero_lem_64 ((by norm_num : 2 ∣ 8).trans d) z s

open PolynomialRingsNs922.H in
theorem core_arithmetic_ne_zero_of_computable_lem : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : MatrixLinearNs1568 (Fin g) r → k, CoreArithmeticNs1482 (y · ≠ 0) →
      ComplexAnalyticNs60 ζ (D (g + r)) ⊤ y → CoreArithmeticNs418 e y := by
  obtain ⟨A, coreArithmeticDef_2748, hA⟩ := abs_sum_le_of_matrix_det_lem
  obtain ⟨B, artinGaloisDef_92, hB⟩ := core_arithmetic_exists_of_computable_lem_2 coreArithmeticDef_2748
  have q := core_arithmetic_eq_lem_20134.mul core_arithmetic_eq_lem_20134
  refine ⟨_, ((q.add (core_arithmetic_eq_lem_5074 2)).mul (((artinGaloisDef_92.sum_iff_lem.mul (q.add (core_arithmetic_eq_lem_5074 3))).pow (q.add (core_arithmetic_eq_lem_5074 1))).add
    (core_arithmetic_eq_lem_5074 1))).1, fun g r k _ e ζ h_step_hyp_7094 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_186 d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := CoreArithmeticNs1462.MatrixLinearNs1492.mvpoly_poly_tot_deg_ne_zero_lem_10 (fun u : IsAbsExistsPred236 g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (PolynomialRingsNs8 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (h_step_hyp_7094 ▸ polynomial_rings_eq_lem_6064 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, matrixDef_726]

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
