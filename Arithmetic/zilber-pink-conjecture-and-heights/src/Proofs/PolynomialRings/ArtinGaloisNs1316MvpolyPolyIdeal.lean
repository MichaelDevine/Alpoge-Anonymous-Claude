import Proofs.PolynomialRings.ArtinGaloisNs1316Hom
import Proofs.ComplexAnalytic.PolynomialRingsNs120NormAbsNe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura Matrix Complex Filter Topology MvPolynomial

theorem mvpolyPolyIdealDef_142 {r r' b : ℕ} {P : MvPolynomial (Fin r) ℂ} {Q : Fin r → MvPolynomial (Fin r') ℂ} (p : P.totalDegree ≤ b)
    (h : ∀ l, (Q l).totalDegree ≤ b) : (aeval Q P).totalDegree ≤ b * b := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h l))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (((Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree hm)).trans p)
theorem ev {r r' : ℕ} (P : MvPolynomial (Fin r) ℂ) (Q : Fin r → MvPolynomial (Fin r') ℂ) (x : V r') :
    eval x (aeval Q P) = eval (fun l => eval x (Q l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem log_card_sum_le_lem {r : ℕ} {f : ℂ → V r} {f' : V r} (h : ∀ i, HasDerivAt (f · i) (f' i) 0) (P : MvPolynomial (Fin r) ℂ) :
    HasDerivAt (fun u => eval (f u) P) (∑ i, f' i * eval (f 0) (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, apply_ite, add_comm,
      mul_comm, mul_left_comm, mul_assoc]

theorem finrank_eq_lem_22 (c2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016) : IsMatrixLinearEqPred912 := by
  intro D M M' b r r' q O O' ψ ψ' G G' S₀ S₁ Q hb val_iff_lem_160 matrix_linear_le_lem_1054 f dq h b' l
  obtain ⟨K⟩ := c2 D
  obtain ⟨Ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := f.deriv_sum_eq_of_coeff_lem
  obtain ⟨Γ, g1, g2⟩ := f.artinGaloisDef_1108
  have mvpoly_poly_eq_lem_1986 : 65536 ≤ b := hb
  have nb : (b + 2) * b ≤ b' := (euclid_norm_eq_lem_8 (by omega) le_rfl le_rfl).2.2.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans ((abelian_heights_le_lem_14 hb).trans l))
  have e : ∀ y ∈ O', ∀ P, eval (ψ' y) (aeval Q P) = eval (ψ y) P := fun y hy P => by
    rw [ev, ← funext (h y hy).2.2.1]
  have g : ∀ y ∈ O', tensorPower b (‖y‖ + ‖ψ y‖) ≤ tensorPower b' (‖y‖ + ‖ψ' y‖) := fun y hy => by
    have a := (h y hy).2.2.2
    have := norm_nonneg y
    have := norm_nonneg (ψ' y)
    have polynomial_rings_eq_lem_4406 : (65536 : ℝ) ≤ b := by exact_mod_cast mvpoly_poly_eq_lem_1986
    refine le_trans ?_ (polynomial_rings_le_lem_1216 (b := b) (by omega) (by nlinarith) nb (by positivity))
    rw [tensorPower] at a
    rw [tensorPower, pow_mul, pow_add]
    have matrix_linear_mem_lem_1776 : (b : ℝ) ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    have matrix_linear_ne_zero_lem_38 : 1 + ‖y‖ ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    generalize (b : ℝ) * (1 + (‖y‖ + ‖ψ' y‖)) = Z at a matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    have matrix_linear_mem_lem_616 : Z ≤ Z ^ b := le_self_pow₀ (by linarith) (by omega)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [sq, ← mul_assoc, mul_comm]
    exact mul_le_mul (by nlinarith) matrix_linear_mem_lem_1776 (by linarith) (by nlinarith)
  refine ⟨⟨f.artin_galois_prop_lem_1672.1.trans (by nlinarith), fun y hy => f.artin_galois_prop_lem_1672.2 y (matrix_linear_le_lem_1054 hy)⟩, fun γ m u y hy => f.inv γ ((show D.core_arithmetic_eq_of_matrix_lem_476 M' ≤ D.core_arithmetic_eq_of_matrix_lem_476 M from
    Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 val_iff_lem_160).trans (a.2 i j)⟩) m) u y (matrix_linear_le_lem_1054 hy), fun y hy => f.fl y (matrix_linear_le_lem_1054 hy),
    ⟨fun j => of fun i k => ∑ l, pderiv j (Q l) * aeval Q (Ω l i k), fun j i k => totalDegree_finsetSum_le
      (s := Finset.univ) (f := fun l => pderiv j (Q l) * aeval Q (Ω l i k)) fun l _ =>
      (totalDegree_mul _ _).trans ((add_le_add ((deriv_tot_deg_lt_of_mvpoly_poly_lem _ _).trans (dq l)) (mvpolyPolyIdealDef_142 (matrix_linear_le_lem_2040 l i k) dq)).trans (by nlinarith)),
      fun β e1 e2 i k => ?_⟩, ⟨Γ.map (aeval Q), fun i k => (mvpolyPolyIdealDef_142 (g1 i k) dq).trans (by nlinarith), fun y hy =>
      (g2 y (matrix_linear_le_lem_1054 hy)).trans (Matrix.ext fun i k => (e y hy _).symm)⟩,
    fun y hy i k => ⟨(f.matrixLinearDef_1292 y (matrix_linear_le_lem_1054 hy) i k).1.trans (g y hy), (f.matrixLinearDef_1292 y (matrix_linear_le_lem_1054 hy) i k).2.trans (g y hy)⟩⟩
  have h0 := e1.self_of_nhds
  have d : ∀ j, DifferentiableAt ℂ (fun u => ψ' (β u) j) 0 := fun j =>
    (((MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_iff_lem_150 K (h _ h0).1).1 ((h _ h0).2.1 j)).differentiableAt.comp 0
      (polynomial_rings_mem_of_has_deriv_deriv_lem K (e1.mono fun u hu => (h _ hu).1) e2)).congr_of_eventuallyEq (e1.mono fun u hu => by
        show _ = ψ' (K.pt (K.cd (β u))) j; rw [(K.bij.2 _ (h _ hu).1).2.1])
  have c : ∀ l, deriv (fun u => ψ (β u) l) 0 = ∑ j, deriv (fun u => ψ' (β u) j) 0 * eval (ψ' (β 0)) (pderiv j (Q l)) := fun l =>
    (EventuallyEq.deriv_eq (e1.mono fun u hu => (h _ hu).2.2.1 l)).trans
      (log_card_sum_le_lem (f := fun u => ψ' (β u)) (fun j => (d j).hasDerivAt) (Q l)).deriv
  rw [polynomial_rings_le_lem_1078 β (e1.mono fun u hu => matrix_linear_le_lem_1054 hu) e2]
  refine congrArg (fun X : CombinatoricsGraphNs978 q => (G (β 0) * X : matrixDef_346 D.n q) i k) (Matrix.ext fun i k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, map_sum, map_mul, e _ h0, c, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
