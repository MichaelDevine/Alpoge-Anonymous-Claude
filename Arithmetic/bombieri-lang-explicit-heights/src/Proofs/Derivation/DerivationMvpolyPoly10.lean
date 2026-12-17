import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

open MvPolynomial Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs6708

open aux_sym_5167.AuxNs5459

variable {n N : ℕ}

theorem deriv_eval_of_mvpoly_lem_3 (G : MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) :
    HasFDerivAt (fun z : AuxStruct22 N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : AuxStruct22 N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem complex_deriv_eq_zero_of_mvpoly_lem (G : MvPolynomial (Fin N) ℂ) {χ : AuxStruct22 n → AuxStruct22 N}
    {y : AuxStruct22 n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : AuxStruct22 n) :
    aux_sym_5438 G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (deriv_eval_of_mvpoly_lem_3 G (χ y)).comp y hχ.hasFDerivAt
  have h_step_51736 : HasFDerivAt (fun z => eval (χ z) G) (0 : AuxStruct22 n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : AuxStruct22 n →L[ℂ] ℂ => L v) (hG.unique h_step_51736)
  simpa [aux_sym_5438, dotProduct] using h1

theorem eval_eq_of_mvpoly_complex_lem_31 {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : AuxStruct22 N) :
    aux_sym_5438 G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [aux_sym_5438, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem complex_deriv_of_mvpoly_lem_9 (Z : aux_sym_280 n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (AuxStruct22 n)} {τ : AuxStruct22 n → ℂ} (hU : Z.auxDef_2664 U τ) {y : AuxStruct22 n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => aux_sym_636 S (z, τ z) / eval z Z.aux_sym_8326) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.aux_sym_8326 ≠ 0 := (hU.2.2 y hy).2
  have aux_sym_398 : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : AuxStruct22 n => eval z P) y :=
    fun P => (deriv_eval_of_mvpoly_lem_3 P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => aux_sym_636 S (z, τ z)) y := by
    simp only [aux_sym_636, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (aux_sym_398 _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((aux_sym_398 Z.aux_sym_8326).fun_inv hd)

theorem complex_deriv_eq_lem_47 {χ : AuxStruct22 n → AuxStruct22 N} {y : AuxStruct22 n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : AuxStruct22 n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end aux_sym_5167.AuxNs5459.AuxNs6708
