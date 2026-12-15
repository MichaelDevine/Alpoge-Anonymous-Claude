import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.SchemesCurves.MSchemesCurvesEq
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.M
open MvPowerSeries PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : PolynomialRingsNs280} {ArtinGaloisNs2926 : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : CoreArithmeticNs3762.MatrixDetStruct4 ArtinGaloisNs2926 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* MatrixLinearNs1250 σ} {Y Y' G : CoreArithmeticNs1920 s.s.N (MatrixLinearNs1250 σ)}
theorem tac_step_4 {B : Type} [CommRing B] (j : ℂ →+* B) : ArtinGaloisNs636 s.H s.μ B :=
  ArtinGaloisNs636.map (A := ℚ) ⟨s.hH.1.matrix_linear_mem_lem_2370.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem artin_galois_eq_lem_1592 (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : CoreArithmeticNs1920 n B}
theorem ideal_sum_mem_lem_4 (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem matrix_linear_prop_of_prod_lem_10 {v : IsPolynomialRingsEqPred490 s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  matrix_sum_eq_lem_22 v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem artin_galois_mem_lem_1092 (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (IsIdealCoeffSumIffPred σ ℂ).matrix _ := fun i j =>
  val_ne_zero_lem_46.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem matrix_eq_lem_648 : (1 : CoreArithmeticNs1920 s.s.N (MatrixLinearNs1250 σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def CoreArithmeticNs1678 (δ : Derivation ℂ (MatrixLinearNs1250 σ) (MatrixLinearNs1250 σ)) (ψ : g.R →+* MatrixLinearNs1250 σ) (Y : CoreArithmeticNs1920 s.s.N (MatrixLinearNs1250 σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem artin_galois_prop_of_deriv_lem (h : ∀ i, CoreArithmeticNs1678 g (pderiv i) ψ Y) {η : MatrixLinearNs1250 σ →+* MatrixLinearNs1250 τ} (l : SchemesCurvesNs64 η) (δ : Derivation ℂ (MatrixLinearNs1250 τ) (MatrixLinearNs1250 τ)) :
    CoreArithmeticNs1678 g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.log_card_sum_le_lem δ _
  unfold CoreArithmeticNs1678 at h ⊢
  simp only [this, h, Matrix.map_mul, ← matrix_sum_eq_lem_132, ← smul_mul_assoc, ← matrix_linear_eq_zero_lem_1314, ← Finset.sum_mul, ← sum_mem_lem_2116]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.log_card_sum_le_lem δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem artin_galois_eq_of_deriv_lem (h : ∀ i, CoreArithmeticNs1678 g (pderiv i) ψ Y) (δ : Derivation ℂ (MatrixLinearNs1250 σ) (MatrixLinearNs1250 σ)) : CoreArithmeticNs1678 g δ ψ Y :=
  artin_galois_prop_of_deriv_lem h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem artin_galois_mem_lem_556 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ IsIdealCoeffSumIffPred σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ ^ k :=
  core_arithmetic_eq_of_ideal_lem_8 g.measurableDef_2 (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem matrix_linear_prop_of_surj_lem_4 (linear_recurrence_eq_lem_476 : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ ^ k) (core_arithmetic_le_lem_1694 : Y.map constantCoeff = 1) (y : Y - Y' ∈ (IsIdealCoeffSumIffPred σ ℂ ^ k).matrix _)
    (e : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ Y) (e' : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)).matrix _ := by
  unfold CoreArithmeticNs1678 at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ IsIdealCoeffSumIffPred σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, coeff_eq_lem_692 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ IsIdealCoeffSumIffPred σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (ideal_mem_lem_162 _)
  have c : ∀ c, ((∑ j, coeff_eq_lem_692 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, coeff_eq_lem_692 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : MatrixLinearNs1250 σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ IsIdealCoeffSumIffPred σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (abs_eq_zero_lem_262 (h (g.t j))))
      (matrix_linear_mem_lem_1880 (ideal_mem_lem_162 (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (coeff_eq_lem_692 σ) - (k : MatrixLinearNs1250 σ) • (Y - Y') ∈ (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)).matrix _ := fun i j => abs_eq_zero_lem_262 (y i j)
  have a' := ideal_sum_mem_lem_4 (matrix_linear_prop_of_prod_lem_10 a) (artin_galois_mem_lem_1092 (core_arithmetic_le_lem_1694.trans matrix_eq_lem_648.symm))
  have b' := ideal_sum_mem_lem_4 (matrix_linear_prop_of_prod_lem_10 b) y
  have c' := ideal_sum_mem_lem_4 (I' := ⊤) (Q := Y) (matrix_linear_prop_of_prod_lem_10 c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, matrix_linear_eq_lem_7996, matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* MatrixLinearNs1250 σ) k ▸ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : MatrixLinearNs1250 σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem matrix_linear_eq_lem_192 (linear_recurrence_eq_lem_476 : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ ^ k) (core_arithmetic_le_lem_1694 : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (IsIdealCoeffSumIffPred σ ℂ ^ k).matrix _) (e : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ Y) (e' : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ' Y')
    (f : CoreArithmeticNs3732 s.H s.μ ((Y - Y').map (mk (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)).matrix _ := by
  have a := matrix_linear_prop_of_surj_lem_4 linear_recurrence_eq_lem_476 h core_arithmetic_le_lem_1694 y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← matrix_sum_eq_lem_132] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.sumDef_80).map ((mk (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ IsIdealCoeffSumIffPred σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (tac_step_4 ((mk _).comp C)).schemesCurvesDef_666 (matrix_linear_iff_of_matrix_lem_60.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := artin_galois_eq_lem_1592 i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨artin_galois_mem_lem_556 o (fun r => Ideal.pow_le_self linear_recurrence_eq_lem_476 (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (matrix_linear_prop_of_prod_lem_10 fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ Y) (e' : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : CoreArithmeticNs3732 s.H s.μ (Y * G)) (f' : CoreArithmeticNs3732 s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (IsIdealCoeffSumIffPred σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => val_ne_zero_lem_46.2 (by rw [map_sub, h, sub_self]), artin_galois_mem_lem_1092 (y.trans y'.symm)⟩
    | succ k ih =>
      refine matrix_linear_eq_lem_192 k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := ideal_sum_mem_lem_4 ih.2 (artin_galois_mem_lem_1092 (matrix_eq_lem_648.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 tendsto_eq_lem_400 fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem artin_galois_eq_lem_7304 {W : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(tac_step_4 (s := s) C).linear_recurrence_eq_lem_504, show constantCoeff ∘ W = 0 from funext h]; simp [ex, sum_eq_zero_lem_176]
theorem artin_galois_eq_lem_838 : IsPolynomialRingsEqPred1606 := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  matrix_linear_eq_of_mvpoly_poly_lem_8 (σ := Unit) o h y y' (artin_galois_eq_of_deriv_lem (fun _ => e) _) (artin_galois_eq_of_deriv_lem (fun _ => e') _)
    (artin_galois_eq_lem_7304 fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def CombinatoricsGraphNs1064 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : CombinatoricsGraphNs1064 →+* ℂ := (Pi.evalRingHom _ z).comp CombinatoricsGraphNs1064.subtype
def core_arithmetic_le_lem : ℂ →+* CombinatoricsGraphNs1064 := (Pi.constRingHom ℂ ℂ).codRestrict CombinatoricsGraphNs1064 fun _ => analyticAt_const
def complexAnalyticDef_4 (a : CombinatoricsGraphNs1064) : CombinatoricsGraphNs1064 := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def MatrixLinearNs2180 : CombinatoricsGraphNs1064 →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem coeff_eventually_lem (a : CombinatoricsGraphNs1064) (n : ℕ) : PowerSeries.coeff n (MatrixLinearNs2180 a) = iteratedDeriv n a.1 0 / n.factorial := by simp [MatrixLinearNs2180]
theorem artin_galois_eq_lem_7844 {a b : CombinatoricsGraphNs1064} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : MatrixLinearNs2180 a = MatrixLinearNs2180 b := PowerSeries.ext fun n => by
  rw [coeff_eventually_lem, coeff_eventually_lem, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem deriv_coeff_eq_lem_42 (a : CombinatoricsGraphNs1064) : MatrixLinearNs2180 (complexAnalyticDef_4 a) = PowerSeries.derivative (MatrixLinearNs2180 a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, coeff_eventually_lem, coeff_eventually_lem, iteratedDeriv_succ', Nat.factorial_succ, complexAnalyticDef_4]; push_cast; field_simp
theorem coeff_eq_lem_492 (a : CombinatoricsGraphNs1064) : PowerSeries.constantCoeff (MatrixLinearNs2180 a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eventually_lem]; simp [ev]
theorem deriv_eq_zero_lem_64 (c : ℂ) : MatrixLinearNs2180 (core_arithmetic_le_lem c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← deriv_coeff_eq_lem_42, show complexAnalyticDef_4 (core_arithmetic_le_lem c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (coeff_eq_lem_492 _)
def T : CombinatoricsGraphNs1064 →+* PowerSeries ℂ where
  __ := MatrixLinearNs2180
  map_one' := deriv_eq_zero_lem_64 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (MatrixLinearNs2180 (a * b)) = PowerSeries.coeff n (MatrixLinearNs2180 a * MatrixLinearNs2180 b) by
    induction n generalizing a b with
    | zero => simp [coeff_eq_lem_492]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← deriv_coeff_eq_lem_42, Derivation.leibniz, ← deriv_coeff_eq_lem_42, ← deriv_coeff_eq_lem_42,
        artin_galois_eq_lem_7844 (b := a * complexAnalyticDef_4 b + b * complexAnalyticDef_4 a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem abs_eq_lem_6 {a b : CombinatoricsGraphNs1064} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (coeff_eventually_lem (a - b) n).symm.trans (by
    rw [show MatrixLinearNs2180 (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, artin_galois_eq_lem_7844⟩
theorem artin_galois_eq_lem_2646 (c : ℂ) : T (core_arithmetic_le_lem c) = PowerSeries.C c := deriv_eq_zero_lem_64 c
def zmodZmodDef_140 : CombinatoricsGraphNs1064 := ⟨id, analyticAt_id⟩
theorem deriv_eq_lem_714 : T zmodZmodDef_140 = PowerSeries.X := PowerSeries.derivative.ext ((deriv_coeff_eq_lem_42 zmodZmodDef_140).symm.trans (by
  rw [show complexAnalyticDef_4 zmodZmodDef_140 = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((coeff_eq_lem_492 _).trans PowerSeries.constantCoeff_X.symm)
theorem artin_galois_eventually_lem_112 {φ S} (h : CoeffStruct6 φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (coeff_eventually_lem _ n).trans (h.2 n).symm
theorem artin_galois_eq_lem_6000 {φ} {a : CombinatoricsGraphNs1064} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : CoeffStruct6 φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (coeff_eventually_lem a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {E : MatrixLinearNs718 s D} {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {Z : IsPolynomialRingsEqPred490 s.s.N ℂ}
theorem mvpoly_poly_eq_lem_294 : PolynomialRingsNs8 s E 0 y ↔ y ∈ D.X ∧ CoreArithmeticNs3762.Frame s.s y E := by simp [PolynomialRingsNs8, ex, sum_eq_zero_lem_176]
theorem artin_galois_ne_zero_lem_16 (h : g.ArtinGaloisNs2186 x y E) : PolynomialRingsNs8 s E 0 y := mvpoly_poly_eq_lem_294.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem artin_galois_ne_zero_lem_632 (h : g.ArtinGaloisNs2186 x y E) : ArtinGaloisNs2926.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = MatrixLinearNs2372.F.linear_recurrence_le_lem (ArtinGaloisNs2926.θ 3) g.i y j :=
  have n : ArtinGaloisNs2926.θ 3 y g.i ≠ 0 := fun z => (ArtinGaloisNs2926.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem artin_galois_eq_zero_lem_558 (h : PolynomialRingsNs8 s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((mvpoly_poly_eq_lem_294.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem matrix_exp_eq_lem {B : Type} [CommRing B] (j : ℂ →+* B) {Z : IsPolynomialRingsEqPred490 s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(tac_step_4 (s := s) j).IsCoreArithmeticEqPred2, one_smul]
  rw [ex, ex, matrix_linear_eq_lem_11984, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem diff_has_deriv_deriv_eventually_lem (h : g.ArtinGaloisNs2186 x y E) (polynomial_rings_lt_lem_158 : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → MatrixLinearNs718 s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.ArtinGaloisNs2186 (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [sum_eq_zero_lem_176] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and matrix_linear_eq_lem_6810.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.sum_eq_of_diff_lem x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, polynomial_rings_lt_lem_158] using n⟩ (by rw [mul_zero, polynomial_rings_lt_lem_158])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, matrix_linear_eq_zero_lem_1314, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem artin_galois_eq_lem_7156 (complex_analytic_eq_lem_406 : IsPolynomialRingsExistsPred156) : IsPolynomialRingsExistsPred318 := fun D ArtinGaloisNs2926 s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := complex_analytic_eq_lem_406 D s E y (artin_galois_ne_zero_lem_16 h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := diff_has_deriv_deriv_eventually_lem h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := artin_galois_eq_zero_lem_558 (artin_galois_ne_zero_lem_16 h)
  let Ξ : g.R →+* CombinatoricsGraphNs1064 := (RingHom.pi ξ).codRestrict CombinatoricsGraphNs1064 fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : CoreArithmeticNs1920 s.s.N CombinatoricsGraphNs1064 := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => coeff_eq_lem_492 _, fun c => (abs_eq_lem_6.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (artin_galois_eq_lem_2646 _), ⟨Y.map T, (Matrix.ext fun i j => coeff_eq_lem_492 _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (deriv_coeff_eq_lem_42 _).symm.trans ?_⟩, fun j => artin_galois_eq_lem_6000 (a.mono fun z k => (artin_galois_ne_zero_lem_632 k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => zmodZmodDef_140 * core_arithmetic_le_lem (Z i) from funext fun i => by simp [deriv_eq_lem_714, artin_galois_eq_lem_2646],
      ← (tac_step_4 (s := s) core_arithmetic_le_lem).linear_recurrence_eq_lem_504, ← Matrix.map_mul]
    refine (abs_eq_lem_6.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (complex_analytic_eq_lem_406 D s _ _ (mvpoly_poly_eq_lem_294.2 k.2)).2.2.1 _ (artin_galois_ne_zero_lem_16 k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (tac_step_4 (s := s) core_arithmetic_le_lem).linear_recurrence_eq_lem_504, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => zmodZmodDef_140 * core_arithmetic_le_lem (Z i)) = z • Z from rfl, matrix_exp_eq_lem (.id ℂ) (by
        rw [matrix_linear_eq_zero_lem_1314, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (artin_galois_eq_lem_7844 (b := (ad s.H.L CombinatoricsGraphNs1064 (∑ j, complexAnalyticDef_4 (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← matrix_sum_eq_lem_132, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← matrix_sum_eq_lem_132]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (deriv_coeff_eq_lem_42 _)

end PureShimura.CoreArithmeticNs1968.M
