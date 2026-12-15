import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.MatrixLinear.PolynomialRingsNs1318MvpolyPolyMvpoly
import Proofs.WittSubspace.KSumIff54

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
open PureShimura Matrix MvPolynomial Filter Topology PolynomialRingsNs1568.K
open W (deriv_eq_zero_lem coreArithmeticDef_224 matrix_eq_lem_36)
open MatrixLinearNs826 (IsMatrixLinearEventuallyPred26)
variable {D : PolynomialRingsNs280} {σ κ : Type} {M w r j k d : ℕ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {P : MvPolynomial σ ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
theorem polynomial_rings_eq_of_mvpoly_poly_lem_42 (h : ∀ o, D.ArtinGaloisNs1316 M w (u · o)) (p : P.IsHomogeneous j) : D.ArtinGaloisNs1316 M (w * j) fun y => eval (u y) P :=
  witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (fun o => (mul_one w).symm ▸ h o) p
theorem core_arithmetic_le_lem_4718 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k g) : D.ArtinGaloisNs1316 M k fun y => f y - g y :=
  witt_subspace_eq_lem_792 (sum_mem_lem_544 Finset.univ (F := ![f, fun y => -1 * g y]) fun i _ => (Fin.forall_fin_two
    (p := fun i => D.ArtinGaloisNs1316 M k (![f, fun y => -1 * g y] i))).2 ⟨h, sum_mem_lem_1720 _ h'⟩ i) fun y _ => by simp [sub_eq_add_neg]
theorem polynomial_rings_le_lem_340 (h : AbelianHeightsNs16.ConvexMeasureNs1494 D M η w) (i) : D.ArtinGaloisNs1316 M w (η · i) := mul_one w ▸ (h.2 1 (η · i)).2 ⟨X i, isHomogeneous_X _ i, by simp⟩
theorem polynomial_rings_eq_lem_3624 [Fintype κ] {v : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : AbelianHeightsNs490 D w v) (p : 0 < k) : AbelianHeightsNs490 D (w * k) fun y i => v y i ^ k :=
  ⟨mul_pos h.1 p, fun j f a => let ⟨C, c⟩ := h.2 (k * j) f (mul_assoc w k j ▸ a); ⟨|C|, fun y m => (c y m).trans (by
    rw [pow_mul]; exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (tot_deg_le_lem_116 _ p) j) (by positivity) (abs_nonneg C))⟩⟩
variable (β) in
def row (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Fin (deriv_eq_zero_lem D + 1) → ℂ := Fin.cons (f y) fun i => matrix_eq_lem_36 D (β i) f y
variable (c : MatrixLinearNs1998 D β cd)
include c
theorem coeff_eq_lem_692 [Fintype σ] (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (p : P.IsHomogeneous d) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = Fin.cons (d * eval (u y) P) fun i => matrix_eq_lem_36 D (β i) (fun x => eval (u x) P) y :=
  funext (Fin.cases ((Finset.sum_apply _ _ _).trans (by simpa [row, mul_comm] using congrArg (eval (u y)) p.sum_X_mul_pderiv))
    fun i => (Finset.sum_apply _ _ _).trans (c.deriv_sum_eq_of_mvpoly_poly_lem_112 h P m i).symm)
theorem witt_subspace_eq_lem_578 [Fintype σ] (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (p : P.IsHomogeneous d) (z : ∀ x ∈ D.X, eval (u x) P = 0) (m : y ∈ D.X) :
    ∑ o, eval (u y) (pderiv o P) • row β (u · o) y = 0 := (coeff_eq_lem_692 c h p m).trans (funext (Fin.cases (mul_eq_zero_of_right _ (z y m))
      fun i => (c.tendsto_deriv_eq_lem (g := fun _ => 0) z m i).trans (by simp [matrix_eq_lem_36])))
theorem deriv_exists_lem_2 {u : IsPolynomialRingsEqPred490 D.n ℝ → Option (Fin (deriv_eq_zero_lem D + 1)) → ℂ} {P} (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (p : P.IsHomogeneous d) (n : P ≠ 0)
    (z : ∀ x ∈ D.X, eval (u x) P = 0) (l : ∀ j < d, ∀ Q, Q.IsHomogeneous j → (∀ x ∈ D.X, eval (u x) Q = 0) → Q = 0) (m : y ∈ D.X)
    (polynomial_rings_lt_lem_158 : W.deriv_dvd_lem D β (fun x i => u x (some i)) y ≠ 0) : ∃ x ∈ D.X, eval (u x) (pderiv none P) ≠ 0 := by
  by_contra! b
  refine n (artin_galois_eq_zero_lem_220 p (z y m) fun d0 o => l _ (Nat.sub_one_lt d0.ne') _ p.pderiv (o.rec b fun i => ?_))
  refine (c.schemes_curves_eq_zero_of_diff_on_diff_lem (mvpoly_poly_tot_deg_exists_lem_30 (RingHom.id ℂ) h _) (c.sum_prod_eq_lem_110 fun i => h (some i)) fun x q => det_norm_eq_zero_of_sum_lem (ρ := fun i => row β (u · (some i)) x)
    (a := fun i => eval (u x) (pderiv (some i) P)) ?_ i).resolve_right fun t => polynomial_rings_lt_lem_158 (t y m)
  simpa only [Fintype.sum_option, b x q, zero_smul, zero_add] using witt_subspace_eq_lem_578 c h p z q
end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs1318
