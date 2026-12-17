module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Proofs.Polynomial.PolyMatrixDet5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3267

section aux_sym_2811
variable {A : Type*} [CommRing A] {T : Polynomial A →+ Polynomial A}

theorem poly_eq_lem_113 {p : ℕ} {c : A}
    (h_step_18917 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) (n : ℕ) (f : Polynomial A) :
    T^[p * n] f = Polynomial.C (c ^ n) * Polynomial.derivative^[n] f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h_step_18917, ih, Polynomial.iterate_derivative_C_mul,
      Function.iterate_succ_apply, pow_succ, Polynomial.C_mul, mul_assoc]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem poly_lin_indep_lem_2 (h : AuxNs2322 T) {c : A} (hc : c ≠ 0)
    (h_step_18917 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_step_32633
  obtain ⟨m, hm, aux_sym_6589⟩ := submodule_lt_of_lin_indep_lem (fun i => T^[i] f) h_step_32633
  refine absurd (le_of_submodule_lin_indep_lem_2 (v := fun i : Fin m => T^[i] f) (poly_lin_indep_lem hf hp) fun i => ?_)
    (not_le.2 hm)
  refine mem_of_submodule_lem_4 (pow_ne_zero (i : ℕ) hc) ?_
  rw [Polynomial.smul_eq_C_mul, ← poly_eq_lem_113 h_step_18917]
  exact submodule_mem_lem_4 T h.smul aux_sym_6589 _

theorem poly_matrix_ne_zero_lem_5 (h : AuxNs2322 T) {c : A} (hc : c ≠ 0)
    (h_step_18917 : ∀ f, T^[p] f = Polynomial.C c * Polynomial.derivative f) {f : Polynomial A} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_step_56129⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1
    (poly_lin_indep_lem_2 h hc h_step_18917 hf hp) g ?_))
  rw [sum_lem_259 fun i => h.poly_le_lem_164 f i, h_step_56129]
  simp

end aux_sym_2811

section aux_sym_1652
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_poly_eq_lem_56 (b : ℕ) (q : aux_sym_7579 p) : mvpolyPolySumDef_10 p b (Polynomial.C q) = Polynomial.C (MvPolynomial.pderiv 0 q) := by
  simp [mvpolyPolySumDef_10, Polynomial.sum_C_index]

theorem mvpoly_poly_eq_lem_39 (b : ℕ) :
    mvpolyPolySumDef_10 p b Polynomial.X = Polynomial.C (-(MvPolynomial.C (b : aux_sym_7328 p) * MvPolynomial.X 1 ^ p * MvPolynomial.X 0 ^ (p - 1))) := by
  simp [mvpolyPolySumDef_10, Polynomial.sum_X_index]

def auxDef_2671 (h_step_24345 : polyPrimeDef_10) (b : ℕ) : aux_sym_1448 p →+ aux_sym_1448 p :=
  AddMonoidHom.mk' (mvpolyPolySumDef_10 p b) fun f g => (h_step_24345 p 0 b 0 f g).2.2.2

theorem aux_lem_7716 (h_step_24345 : polyPrimeDef_10) (b : ℕ) : AuxNs2322 (auxDef_2671 p h_step_24345 b) where
  mul f g := by
    change mvpolyPolySumDef_10 p b (f * g) = f * mvpolyPolySumDef_10 p b g + g * mvpolyPolySumDef_10 p b f
    rw [(h_step_24345 p 0 b 0 f g).2.2.1]
    ring
  const q := ⟨_, mvpoly_poly_eq_lem_56 p b q⟩
  var := ⟨_, mvpoly_poly_eq_lem_39 p b⟩

end aux_sym_1652

theorem aux_lem_28109 (h_step_51989 : AuxNs4136) (h_step_24345 : polyPrimeDef_10) : polyDetPrimeDef_4 := by
  intro p _ b T Q aux_sym_989 aux_sym_6233 hQ hT h_step_18917
  subst hT
  haveI : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  haveI : CharP (aux_sym_7579 p) p := charP_of_injective_algebraMap (algebraMap (aux_sym_7328 p) (aux_sym_7579 p)).injective p
  have hb : (b : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (aux_sym_7328 p) p]
    exact fun h => absurd (Nat.le_of_dvd aux_sym_989 h) (not_le.2 aux_sym_6233)
  have hc : (MvPolynomial.C (b : aux_sym_7328 p) * MvPolynomial.X 1 ^ p : aux_sym_7579 p) ≠ 0 :=
    mul_ne_zero (by rwa [Ne, MvPolynomial.C_eq_zero]) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  exact poly_matrix_ne_zero_lem_5 (aux_lem_7716 p h_step_24345 b) hc (h_step_51989 p b) hQ h_step_18917

end aux_sym_5167.AuxNs191.aux_sym_9507
