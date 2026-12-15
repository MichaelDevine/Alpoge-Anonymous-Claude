module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Proofs.MatrixLinear.MatrixLinearSaturationNsSaturationAbsExistsPred10

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.MatrixLinearSaturationNs

section core_arithmetic_eq_lem_6186
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem poly_deriv_eq_lem_64 {p : ℕ} {c : A}
    (h_prime_mem_hyp_6 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h_prime_mem_hyp_6, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem nat_deg_eq_of_poly_lin_indep_lem (h : CoreArithmeticNs1322 T) {c : A} (hc : c ≠ 0)
    (h_prime_mem_hyp_6 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_lin_indep_not_hyp
  obtain ⟨m, hm, core_arithmetic_eq_lem_15176⟩ := submodule_exists_of_lin_indep_lem (fun i => T^[i] f) h_lin_indep_not_hyp
  refine absurd (matrix_linear_le_of_lin_indep_submodule_lem_2 (v := fun i : Fin m => T^[i] f) (deriv_nat_deg_eq_of_lin_indep_lem hf hp) fun i => ?_)
    (not_le.2 hm)
  refine matrix_linear_mem_of_submodule_lem_2 (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← poly_deriv_eq_lem_64 h_prime_mem_hyp_6]
  exact submodule_mem_lem_26 T h.smul core_arithmetic_eq_lem_15176 _

theorem matrix_det_ne_zero_of_poly_deriv_lem (h : CoreArithmeticNs1322 T) {c : A} (hc : c ≠ 0)
    (h_prime_mem_hyp_6 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_le_hyp_15442⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (nat_deg_eq_of_poly_lin_indep_lem h hc h_prime_mem_hyp_6 hf hp) g ?_))
  rw [matrix_coeff_eq_of_nat_deg_sum_lem fun i => h.matrix_coeff_nat_deg_le_lem_2 f i, h_le_hyp_15442]
  simp

end core_arithmetic_eq_lem_6186

section matrixDef_160
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_poly_deriv_eq_lem_182 (b : ℕ) (q : MatrixLinearNs1918 p) : mvpolyPolyDerivDef_70 p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [mvpolyPolyDerivDef_70, Polynomial.sum_C_index]

theorem mvpoly_poly_eq_lem_1064 (b : ℕ) :
    mvpolyPolyDerivDef_70 p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : CoreArithmeticNs2718 p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [mvpolyPolyDerivDef_70, Polynomial.sum_X_index]

def matrixLinearDef_304 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b : ℕ) : ArtinGaloisNs444 p →+ ArtinGaloisNs444 p :=
  AddMonoidHom.mk' (mvpolyPolyDerivDef_70 p b) fun f g => (h_step_hyp_27522 p 0 b 0 f g).2.2.2

theorem matrix_linear_prop_lem_552 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b : ℕ) : CoreArithmeticNs1322 (matrixLinearDef_304 p h_step_hyp_27522 b) where
  mul f g := by
    change mvpolyPolyDerivDef_70 p b (f * g) = f * mvpolyPolyDerivDef_70 p b g + g * mvpolyPolyDerivDef_70 p b f
    rw [(h_step_hyp_27522 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, mvpoly_poly_deriv_eq_lem_182 p b q⟩
  var := ⟨_, mvpoly_poly_eq_lem_1064 p b⟩

end matrixDef_160

theorem matrix_linear_eq_lem_11844 (h_step_hyp_58728 : PolynomialRingsNs1418) (h_step_hyp_27522 : IsPrimeNatDegLePred) : IsDetPrimeNatDegNeZeroPred := by
  intro p _ b T Q polynomial_rings_eq_lem_496 abelian_heights_eq_lem_1782 hQ hT h_prime_mem_hyp_6
  subst hT
  haveI : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  haveI : CharP (MatrixLinearNs1918 p) p := charP_of_injective_algebraMap (algebraMap (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p)).injective p
  have hb : (b : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    exact fun h => absurd (Nat.le_of_dvd polynomial_rings_eq_lem_496 h) (not_le.2 abelian_heights_eq_lem_1782)
  have hc : (MvPolynomial.C (b : CoreArithmeticNs2718 p) * MvPolynomial.X 1 ^ p : MatrixLinearNs1918 p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact matrix_det_ne_zero_of_poly_deriv_lem (matrix_linear_prop_lem_552 p h_step_hyp_27522 b) hc (h_step_hyp_58728 p b) hQ h_prime_mem_hyp_6

end Arithmetic2.Roth.WittSubspaceNs1056
