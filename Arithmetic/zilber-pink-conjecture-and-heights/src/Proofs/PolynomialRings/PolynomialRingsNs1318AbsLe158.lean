import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinear Z) {P : MvPolynomial σ ℂ}
theorem abs_le_lem_158 {D : PolynomialRingsNs280} (s : ArtinGaloisNs818 D Z) : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : PolynomialRingsNs1906 (witt_subspace_le_lem_560 s.1) D.L 0 := ⟨s.2.1⟩
  have := ((CoreArithmeticNs186.norm_le_lem_130 _ _ (matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 s.1) 99 (b := (matrix_linear_mem_lem_2370 D.L ℂ).det) (by decide) ()) (polynomial_rings_le_lem_248 s.1 99))).2.2.2.2.2.2 (matrix_linear_mem_lem_2370 D.L ℤ).det
    ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem linear_recurrence_dvd_of_coprime_supp_lem {q : ℚ} (h : PolynomialRingsNs410 Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((CoreArithmeticNs186.norm_le_lem_130 _ _ (K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem polynomial_rings_prop_lem_630 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) {D : PolynomialRingsNs280} {α y} (s : ArtinGaloisNs818 D Z) (a : D.MatrixLinearNs62 D α) (q : MatrixLinearNs1734 Z α) (c : CoreArithmeticNs782 D Z y) :
    CoreArithmeticNs782 D (A 1 Z) (W.coreArithmeticDef_224 α y) := by
  obtain ⟨-, -, e, b, -⟩ := complex_analytic_eq_lem_634 D D _ _ y a (L.abelian_heights_eq_lem_404 (core_arithmetic_le_lem_6338 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.1)
  exact ⟨((abs_subset_lem D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.finrankDef_12 · _) b).trans (e.trans (((abs_subset_lem D).2.1 y c.1.1).1 c.1))),
    PolynomialRingsNs882.matrix_linear_eq_lem_120 s.1 s.2.1.1 (fun x => K.P.coeff_ne_zero_lem_18 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
