import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.Derivation.DerivationMvpolyMatrixEq56
import Proofs.Matrix.MatrixDetSubmoduleEq54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.M
open MvPowerSeries aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_5200 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.L Matrix Ideal.Quotient Topology
open Filter hiding mk

variable {D : AuxStruct54} {aux_sym_10149 : D.AuxNs171} {s : AuxStruct242} {K : IntermediateField ℚ ℂ} {N k : ℕ} {g : AuxNs6498.DerivationMatrixDetStruct aux_sym_10149 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ ψ' : g.R →+* aux_sym_4890 σ} {Y Y' G : aux_sym_5046 s.s.N (aux_sym_4890 σ)}
theorem aux_sym_1573 {B : Type} [CommRing B] (j : ℂ →+* B) : AuxStruct77 s.H s.μ B :=
  AuxStruct77.map (A := ℚ) ⟨s.hH.1.aux_sym_9261.isUnit, by norm_num, fun i => by
    have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ (j.comp (algebraMap ℚ ℂ))
theorem aux_eq_lem_2761 (j : Fin s.s.m) : s.H.wt (s.s.low j).1 ⬝ᵥ s.μ = -1 := by
  have := s.hH.2.2 (s.s.low j).1; rw [(s.s.low j).2] at this; simpa [add_eq_zero_iff_eq_neg] using this
section
variable {B : Type} [CommRing B] {I I' : Ideal B} {n : ℕ} {P Q : aux_sym_5046 n B}
theorem aux_mem_lem_2030 (a : P ∈ I.matrix _) (b : Q ∈ I'.matrix _) : P * Q ∈ (I * I').matrix _ := fun i j =>
  show ∑ l, P i l * Q l j ∈ I * I' from sum_mem fun l _ => Ideal.mul_mem_mul (a i l) (b l j)
theorem aux_lem_31000 {v : aux_sym_3583 s.s.N B} (a : ∀ c, v c ∈ I) : ad s.H.L B v ∈ I.matrix _ := fun i j =>
  sum_eq_lem_148 v i j ▸ sum_mem fun c _ => Ideal.mul_mem_right _ _ (a c)
end
theorem complex_mem_lem_66 (h : Y.map constantCoeff = Y'.map constantCoeff) : Y - Y' ∈ (aux_sym_2169 σ ℂ).matrix _ := fun i j =>
  aux_sym_5023.2 ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ h i j)))
omit [Fintype σ] in
theorem aux_eq_lem_3478 : (1 : aux_sym_5046 s.s.N (aux_sym_4890 σ)).map constantCoeff = 1 := Matrix.map_one _ (map_zero _) (map_one _)
variable (g) in
def aux_sym_4312 (δ : Derivation ℂ (aux_sym_4890 σ) (aux_sym_4890 σ)) (ψ : g.R →+* aux_sym_4890 σ) (Y : aux_sym_5046 s.s.N (aux_sym_4890 σ)) : Prop :=
  Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
theorem of_derivation_mvpoly_lem_6 (h : ∀ i, aux_sym_4312 g (pderiv i) ψ Y) {η : aux_sym_4890 σ →+* aux_sym_4890 τ} (l : aux_sym_658 η) (δ : Derivation ℂ (aux_sym_4890 τ) (aux_sym_4890 τ)) :
    aux_sym_4312 g δ (η.comp ψ) (Y.map η) := by
  have : (Y.map η).map δ = ∑ i, δ (η (X i)) • (Y.map (pderiv i)).map η := Matrix.ext fun a b => by
    rw [Matrix.sum_apply]; exact l.aux_decl_49 δ _
  unfold aux_sym_4312 at h ⊢
  simp only [this, h, Matrix.map_mul, ← aux_eq_lem_10227, ← smul_mul_assoc, ← aux_sym_8511, ← Finset.sum_mul, ← sum_eq_of_finset_lem_161]
  congr 2; funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul,
    fun j => l.aux_decl_49 δ (ψ (g.t j)), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem of_derivation_mvpoly_lem (h : ∀ i, aux_sym_4312 g (pderiv i) ψ Y) (δ : Derivation ℂ (aux_sym_4890 σ) (aux_sym_4890 σ)) : aux_sym_4312 g δ ψ Y :=
  of_derivation_mvpoly_lem_6 h (η := .id _) ⟨fun _ => rfl, fun _ => rfl⟩ δ
theorem complex_mem_lem_35 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ aux_sym_2169 σ ℂ) (t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ aux_sym_2169 σ ℂ ^ k) (r) :
    ψ r - ψ' r ∈ aux_sym_2169 σ ℂ ^ k :=
  aux_lem_10300 g.aux_sym_4369 (MvPolynomial.ringHom_ext (by simp [o]) fun j => by simpa using Ideal.Quotient.eq.2 (t j)) h r
theorem aux_sym_10407 (aux_sym_5270 : k ≠ 0) (h : ∀ r, ψ r - ψ' r ∈ aux_sym_2169 σ ℂ ^ k) (aux_sym_2778 : Y.map constantCoeff = 1) (y : Y - Y' ∈ (aux_sym_2169 σ ℂ ^ k).matrix _)
    (e : aux_sym_4312 g (aux_sym_7523 σ) ψ Y) (e' : aux_sym_4312 g (aux_sym_7523 σ) ψ' Y') :
    Y - Y' - ad s.H.L _ (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) ∈ (aux_sym_2169 σ ℂ ^ (k + 1)).matrix _ := by
  unfold aux_sym_4312 at e e'
  have a : ∀ c, (∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ aux_sym_2169 σ ℂ ^ k := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)
  have b : ∀ c, (∑ j, aux_sym_7523 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) c ∈ aux_sym_2169 σ ℂ := fun c => by
    rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (complex_mem_lem_56 _)
  have c : ∀ c, ((∑ j, aux_sym_7523 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) - (∑ j, aux_sym_7523 σ (ψ' (g.t j)) • fun c => ψ' (g.A j c)) -
      (k : aux_sym_4890 σ) • ∑ j, (ψ (g.t j) - ψ' (g.t j)) • fun c => ψ (g.A j c)) c ∈ aux_sym_2169 σ ℂ ^ (k + 1) := fun c => by
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_mem fun j _ => (congrArg (· ∈ _) ?_).mp (add_mem (Ideal.mul_mem_right (ψ (g.A j c)) _ (complex_mem_lem_46 (h (g.t j))))
      (aux_mem_lem_1848 (complex_mem_lem_56 (ψ' (g.t j))) (h (g.A j c))))
    rw [map_sub]; ring
  have d : (Y - Y').map (aux_sym_7523 σ) - (k : aux_sym_4890 σ) • (Y - Y') ∈ (aux_sym_2169 σ ℂ ^ (k + 1)).matrix _ := fun i j => complex_mem_lem_46 (y i j)
  have a' := aux_mem_lem_2030 (aux_lem_31000 a) (complex_mem_lem_66 (aux_sym_2778.trans aux_eq_lem_3478.symm))
  have b' := aux_mem_lem_2030 (aux_lem_31000 b) y
  have c' := aux_mem_lem_2030 (I' := ⊤) (Q := Y) (aux_lem_31000 c) fun _ _ => trivial
  rw [← pow_succ] at a'; rw [← pow_succ'] at b'; rw [Ideal.mul_top, aux_sym_6328, aux_sym_6328, aux_sym_8511] at c'
  rw [Matrix.map_sub _ (map_sub _), e, e'] at d
  intro i j
  refine (Ideal.unit_mul_mem_iff_mem _ (map_natCast (C : ℂ →+* aux_sym_4890 σ) k ▸ (Nat.cast_ne_zero.2 aux_sym_5270).isUnit.map C)).1
    ((congrArg (· ∈ _) ?_).mp (add_mem (sub_mem (add_mem (b' i j) (c' i j)) (d i j)) (Ideal.mul_mem_left _ (k : aux_sym_4890 σ) (a' i j))))
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem aux_sym_302 (aux_sym_5270 : k ≠ 0) (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, ψ r - ψ' r ∈ aux_sym_2169 σ ℂ ^ k) (aux_sym_2778 : Y.map constantCoeff = 1)
    (y : Y - Y' ∈ (aux_sym_2169 σ ℂ ^ k).matrix _) (e : aux_sym_4312 g (aux_sym_7523 σ) ψ Y) (e' : aux_sym_4312 g (aux_sym_7523 σ) ψ' Y')
    (f : AuxNs6441 s.H s.μ ((Y - Y').map (mk (aux_sym_2169 σ ℂ ^ (k + 1))))) :
    (∀ r, ψ r - ψ' r ∈ aux_sym_2169 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (aux_sym_2169 σ ℂ ^ (k + 1)).matrix _ := by
  have a := aux_sym_10407 aux_sym_5270 h aux_sym_2778 y e e'
  rw [show (Y - Y').map (mk _) = (ad s.H.L _ _).map (mk _) from Matrix.ext fun i j => Ideal.Quotient.eq.2 (a i j), ← aux_eq_lem_10227] at f
  have u := ((isUnit_iff_isUnit_det _).2 g.aux_sym_1211).map ((mk (aux_sym_2169 σ ℂ ^ (k + 1))).comp ψ).mapMatrix
  have t : ∀ j, ψ (g.t j) - ψ' (g.t j) ∈ aux_sym_2169 σ ℂ ^ (k + 1) := fun j => eq_zero_iff_mem.1 (congrFun (vecMul_injective_of_isUnit u
    (a₁ := fun j => mk _ (ψ (g.t j) - ψ' (g.t j))) (a₂ := 0) ((funext fun i => by_contra fun n => by
      have : 0 ≤ s.H.wt _ ⬝ᵥ s.μ := (aux_sym_1573 ((mk _).comp C)).aux_sym_8367 (aux_iff_lem_1697.1 f) (s.s.low i).1 fun z => n (by
        simpa [vecMul, dotProduct] using z)
      have := aux_eq_lem_2761 i; omega).trans (zero_vecMul _).symm)) j)
  refine ⟨complex_mem_lem_35 o (fun r => Ideal.pow_le_self aux_sym_5270 (h r)) t, sub_add_cancel (Y - Y') _ ▸ add_mem a (aux_lem_31000 fun c => ?_)⟩
  rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (t j)
theorem aux_lem_361 (o : ∀ a, ψ (g.o a) = ψ' (g.o a)) (h : ∀ r, constantCoeff (ψ r) = constantCoeff (ψ' r)) (y : Y.map constantCoeff = 1)
    (y' : Y'.map constantCoeff = 1) (e : aux_sym_4312 g (aux_sym_7523 σ) ψ Y) (e' : aux_sym_4312 g (aux_sym_7523 σ) ψ' Y') (u : G.map constantCoeff = 1)
    (f : AuxNs6441 s.H s.μ (Y * G)) (f' : AuxNs6441 s.H s.μ (Y' * G)) : ψ = ψ' := by
  have : ∀ k, (∀ r, ψ r - ψ' r ∈ aux_sym_2169 σ ℂ ^ (k + 1)) ∧ Y - Y' ∈ (aux_sym_2169 σ ℂ ^ (k + 1)).matrix _ := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact ⟨fun r => aux_sym_5023.2 (by rw [map_sub, h, sub_self]), complex_mem_lem_66 (y.trans y'.symm)⟩
    | succ k ih =>
      refine aux_sym_302 k.succ_ne_zero o ih.1 y ih.2 e e' fun i j l => eq_zero_iff_mem.2 ?_
      have := aux_mem_lem_2030 ih.2 (complex_mem_lem_66 (aux_eq_lem_3478.trans u.symm)) i j
      rwa [← pow_succ, mul_sub, mul_one, sub_mul, Matrix.sub_apply, Matrix.sub_apply (Y * G), f i j l, f' i j l, sub_self,
        sub_zero] at this
  exact RingHom.ext fun r => sub_eq_zero.1 (aux_lem_465 aux_sym_7045 fun k => Ideal.pow_le_pow_right k.le_succ ((this k).1 r))
omit [Fintype σ] in
theorem aux_eq_lem_11651 {W : aux_sym_3583 s.s.N (aux_sym_4890 σ)} (h : ∀ i, constantCoeff (W i) = 0) : (ex s.H W).map constantCoeff = 1 := by
  rw [(aux_sym_1573 (s := s) C).aux_eq_lem_8174, show constantCoeff ∘ W = 0 from funext h]; simp [ex, aux_eq_zero_lem_1359]
theorem aux_sym_1132 : powerSeriesRingHomComplexDef_3 := fun _ _ _ _ _ _ _ _ _ h o ⟨_, y, f, e⟩ ⟨_, y', f', e'⟩ =>
  aux_lem_361 (σ := Unit) o h y y' (of_derivation_mvpoly_lem (fun _ => e) _) (of_derivation_mvpoly_lem (fun _ => e') _)
    (aux_eq_lem_11651 fun _ => (map_mul _ _ _).trans (mul_eq_zero_of_left (constantCoeff_X ()) _)) f f'

def aux_sym_10665 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  zero_mem' := analyticAt_const
  neg_mem' := AnalyticAt.neg
def ev (z : ℂ) : aux_sym_10665 →+* ℂ := (Pi.evalRingHom _ z).comp aux_sym_10665.subtype
def aux_sym_13 : ℂ →+* aux_sym_10665 := (Pi.constRingHom ℂ ℂ).codRestrict aux_sym_10665 fun _ => analyticAt_const
def aux_decl_316 (a : aux_sym_10665) : aux_sym_10665 := ⟨deriv a.1, AnalyticAt.deriv a.2⟩
def aux_sym_8380 : aux_sym_10665 →+ PowerSeries ℂ := .mk' (fun a => PowerSeries.mk fun n => iteratedDeriv n a.1 0 / n.factorial) fun a b =>
  PowerSeries.ext fun n => by simp [iteratedDeriv_add (AnalyticAt.contDiffAt a.2) (AnalyticAt.contDiffAt b.2), add_div]
theorem power_series_deriv_eq_lem (a : aux_sym_10665) (n : ℕ) : PowerSeries.coeff n (aux_sym_8380 a) = iteratedDeriv n a.1 0 / n.factorial := by simp [aux_sym_8380]
theorem eq_of_eventually_nhds_lem_4 {a b : aux_sym_10665} (h : ∀ᶠ z in 𝓝 0, ev z a = ev z b) : aux_sym_8380 a = aux_sym_8380 b := PowerSeries.ext fun n => by
  rw [power_series_deriv_eq_lem, power_series_deriv_eq_lem, EventuallyEq.iteratedDeriv_eq (f := a.1) (g := b.1) n h]
theorem power_series_eq_lem_18 (a : aux_sym_10665) : aux_sym_8380 (aux_decl_316 a) = PowerSeries.derivative (aux_sym_8380 a) := PowerSeries.ext fun n => by
  rw [PowerSeries.coeff_derivative, power_series_deriv_eq_lem, power_series_deriv_eq_lem, iteratedDeriv_succ', Nat.factorial_succ, aux_decl_316]; push_cast; field_simp
theorem power_series_eq_lem_13 (a : aux_sym_10665) : PowerSeries.constantCoeff (aux_sym_8380 a) = ev 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, power_series_deriv_eq_lem]; simp [ev]
theorem power_series_eq_of_complex_lem_2 (c : ℂ) : aux_sym_8380 (aux_sym_13 c) = PowerSeries.C c := PowerSeries.derivative.ext (by
  rw [← power_series_eq_lem_18, show aux_decl_316 (aux_sym_13 c) = 0 from Subtype.ext (deriv_const' c), map_zero, PowerSeries.derivative_C]) (power_series_eq_lem_13 _)
def T : aux_sym_10665 →+* PowerSeries ℂ where
  __ := aux_sym_8380
  map_one' := power_series_eq_of_complex_lem_2 1
  map_mul' a b := PowerSeries.ext fun n => show PowerSeries.coeff n (aux_sym_8380 (a * b)) = PowerSeries.coeff n (aux_sym_8380 a * aux_sym_8380 b) by
    induction n generalizing a b with
    | zero => simp [power_series_eq_lem_13]
    | succ n ih =>
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, ← power_series_eq_lem_18, Derivation.leibniz, ← power_series_eq_lem_18, ← power_series_eq_lem_18,
        eq_of_eventually_nhds_lem_4 (b := a * aux_decl_316 b + b * aux_decl_316 a), map_add, map_add, ih, ih, map_add, smul_eq_mul, smul_eq_mul]
      filter_upwards [AnalyticAt.eventually_analyticAt a.2, AnalyticAt.eventually_analyticAt b.2] with z u v
      exact (deriv_mul u.differentiableAt v.differentiableAt).trans ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))
theorem aux_lem_167 {a b : aux_sym_10665} : T a = T b ↔ ∀ᶠ z in 𝓝 0, ev z a = ev z b := ⟨fun h => by
  have := AnalyticAt.hasFPowerSeriesAt (a - b).2
  rw [show (fun n => _) = 0 from funext fun n => (power_series_deriv_eq_lem (a - b) n).symm.trans (by
    rw [show aux_sym_8380 (a - b) = 0 from (map_sub T a b).trans (sub_eq_zero.2 h)]; rfl),
    (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).2 rfl] at this
  exact this.eventually_eq_zero.mono fun z => sub_eq_zero.1, eq_of_eventually_nhds_lem_4⟩
theorem power_series_eq_of_complex_lem (c : ℂ) : T (aux_sym_13 c) = PowerSeries.C c := power_series_eq_of_complex_lem_2 c
def aux_sym_5491 : aux_sym_10665 := ⟨id, analyticAt_id⟩
theorem power_series_eq_lem_23 : T aux_sym_5491 = PowerSeries.X := PowerSeries.derivative.ext ((power_series_eq_lem_18 aux_sym_5491).symm.trans (by
  rw [show aux_decl_316 aux_sym_5491 = 1 from Subtype.ext deriv_id', PowerSeries.derivative_X]; exact map_one T))
  ((power_series_eq_lem_13 _).trans PowerSeries.constantCoeff_X.symm)
theorem aux_eq_lem_10026 {φ S} (h : aux_decl_553 φ S) : T ⟨φ, h.1⟩ = S := PowerSeries.ext fun n => (power_series_deriv_eq_lem _ n).trans (h.2 n).symm
theorem of_eventually_nhds_lem_5 {φ} {a : aux_sym_10665} (h : ∀ᶠ z in 𝓝 0, ev z a = φ z) : aux_decl_553 φ (T a) :=
  ⟨AnalyticAt.congr a.2 h, fun n => (power_series_deriv_eq_lem a n).trans (by rw [EventuallyEq.iteratedDeriv_eq (f := a.1) n h])⟩

variable {x : g.R →+* ℂ} {y : aux_sym_3583 D.n ℝ} {E : aux_sym_2504 s D} {w : ℂ → aux_sym_3583 D.n ℝ} {Z : aux_sym_3583 s.s.N ℂ}
theorem aux_sym_1498 : AuxNs30 s E 0 y ↔ y ∈ D.X ∧ AuxNs6498.Frame s.s y E := by simp [AuxNs30, ex, aux_eq_zero_lem_1359]
theorem aux_lem_900 (h : g.aux_sym_7508 x y E) : AuxNs30 s E 0 y := aux_sym_1498.2 ⟨(g.fr x y E h).1, (g.fr x y E h).2.1⟩
theorem aux_ne_zero_lem_879 (h : g.aux_sym_7508 x y E) : aux_sym_10149.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = aux_sym_9078.F.aux_sym_138 (aux_sym_10149.θ 3) g.i y j :=
  have n : aux_sym_10149.θ 3 y g.i ≠ 0 := fun z => (aux_sym_10149.base 3 three_pos dvd_rfl).1.model.ne y (g.fr x y E h).1 (funext fun j => by
    rw [← (g.fr x y E h).2.2.1 j, z, mul_zero]; rfl)
  ⟨n, fun j => eq_div_of_mul_eq n ((g.fr x y E h).2.2.1 j)⟩
theorem aux_eq_lem_9693 (h : AuxNs30 s E 0 y) : ∃ S : Matrix (Fin D.n) (Fin s.s.N) ℂ, E * S = 1 := by
  obtain ⟨S, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq
    ((aux_sym_1498.1 h).2.1.trans (Module.finrank_fin_fun ℂ).symm))
  exact ⟨LinearMap.toMatrix' S, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact e)⟩
theorem aux_eq_lem_7269 {B : Type} [CommRing B] (j : ℂ →+* B) {Z : aux_sym_3583 s.s.N B} (h : ad s.H.L B Z ^ 3 = 0) : ex s.H (-Z) * ex s.H Z = 1 := by
  have t : (Ring.inverse (2 : B) * 2) • ad s.H.L B Z ^ 2 = ad s.H.L B Z ^ 2 := by rw [(aux_sym_1573 (s := s) j).aux_sym_105, one_smul]
  rw [ex, ex, aux_eq_lem_14178, neg_sq]
  generalize ad s.H.L B Z = a, Ring.inverse (2 : B) = c at h t
  have h4 : a ^ 2 * a ^ 2 = 0 := by rw [← pow_add, pow_succ, h, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, smul_mul_assoc, mul_smul_comm, h4]
  simp only [← pow_succ, ← pow_succ', ← sq]
  linear_combination (norm := module) t
theorem ring_hom_complex_eq_of_analytic_lem (h : g.aux_sym_7508 x y E) (aux_sym_6643 : w 0 = y) (m : ∀ᶠ z in 𝓝 0, w z ∈ D.X) (aux_sym_5420 : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0) :
    ∃ (ξ : ℂ → g.R →+* ℂ) (F : ℂ → aux_sym_2504 s D), ξ 0 = x ∧ F 0 = E ∧ ∀ᶠ z in 𝓝 (0 : ℂ), g.aux_sym_7508 (ξ z) (w z) (F z) ∧
      (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
        ((ad s.s.L ℂ (∑ j, deriv (ξ · (g.t j)) z • fun c' => ξ z (g.A j c')) * F z) c k) z := by
  by_cases c : ∀ᶠ z in 𝓝 0, w z = y
  · exact ⟨fun _ => x, fun _ => E, rfl, rfl, c.mono fun z e => ⟨e ▸ h, fun _ => differentiableAt_const _, fun c k => by
      simpa [aux_eq_zero_lem_1359] using hasDerivAt_const z _⟩⟩
  obtain ⟨ε, e0, b⟩ := Metric.eventually_nhds_iff_ball.1 (m.and aux_sym_5420.eventually_analyticAt)
  have e1 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 e0.ne'
  have l : ∀ t : ℂ, ε * t ∈ Metric.ball (0 : ℂ) ε ↔ t ∈ Metric.ball (0 : ℂ) 1 := fun t => by simp [abs_of_pos e0, e0]
  obtain ⟨z, n, r⟩ := ((not_eventually.1 c).and_eventually (Metric.ball_mem_nhds 0 e0)).exists
  obtain ⟨ξ, F, a0, a1, a⟩ := g.aux_sym_5950 x y E (fun t => w (ε * t)) h ⟨fun i t m => ((differentiableAt_pi.1
    (b _ ((l t).2 m)).2.differentiableAt i).comp t (differentiableAt_id.const_mul _)).differentiableWithinAt,
    fun t m => (b _ ((l t).2 m)).1, (ε : ℂ)⁻¹ * z, (l _).1 (by rwa [mul_inv_cancel_left₀ e1]), by
      simpa only [mul_inv_cancel_left₀ e1, mul_zero, aux_sym_6643] using n⟩ (by rw [mul_zero, aux_sym_6643])
  refine ⟨fun z => ξ ((ε : ℂ)⁻¹ * z), fun z => F ((ε : ℂ)⁻¹ * z), by simpa using a0, by simpa using a1,
    (((continuous_const_mul (ε : ℂ)⁻¹).tendsto' 0 0 (mul_zero _)).eventually a).mono fun z ⟨u, v, d⟩ =>
    ⟨by rwa [mul_inv_cancel_left₀ e1] at u, fun r => (v r).comp z (differentiableAt_id.const_mul _), fun c k => ?_⟩⟩
  refine ((d c k).comp z (hasDerivAt_const_mul (ε : ℂ)⁻¹)).congr_deriv ?_
  simp only [fun r => deriv_comp_mul_left (ε : ℂ)⁻¹ (ξ · r) z, smul_assoc, ← Finset.smul_sum, aux_sym_8511, Matrix.smul_mul,
    Matrix.smul_apply]
  exact mul_comm _ _
theorem aux_sym_7620 (aux_sym_4597 : complexAnalyticNhdsDef_3) : powerSeriesRingHomComplexDef_2 := fun D aux_sym_10149 s K N g x y E Z w h l => by
  obtain ⟨u, -, -, -, b⟩ := aux_sym_4597 D s E y (aux_lem_900 h)
  obtain ⟨ξ, F, rfl, rfl, a⟩ := ring_hom_complex_eq_of_analytic_lem h (u _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :)) (l.2.mono fun _ => And.left) ((b Z l.1).2 w l).1
  obtain ⟨S, e⟩ := aux_eq_lem_9693 (aux_lem_900 h)
  let Ξ : g.R →+* aux_sym_10665 := (RingHom.pi ξ).codRestrict aux_sym_10665 fun r =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 (a.mono fun z k => k.2.1 r)
  have d := a.mono fun z k i j => HasDerivAt.fun_sum (u := Finset.univ) fun c _ => (k.2.2 i c).mul_const (S c j)
  let Y : aux_sym_5046 s.s.N aux_sym_10665 := of fun i j => ⟨fun z => (F z * S) i j,
    Complex.analyticAt_iff_eventually_differentiableAt.2 (d.mono fun z k => (k i j).differentiableAt)⟩
  have y : ∀ z, Y.map (ev z) = F z * S := fun _ => rfl
  refine ⟨T.comp Ξ, fun r => power_series_eq_lem_13 _, fun c => (aux_lem_167.2 (a.mono fun z k => ((g.all _).1 ⟨_, _, k.1⟩ c).trans
    ((g.all _).1 ⟨_, _, h⟩ c).symm)).trans (power_series_eq_of_complex_lem _), ⟨Y.map T, (Matrix.ext fun i j => power_series_eq_lem_13 _).trans e, fun i j o => ?_,
    Matrix.ext fun i j => (power_series_eq_lem_18 _).symm.trans ?_⟩, fun j => of_eventually_nhds_lem_5 (a.mono fun z k => (aux_ne_zero_lem_879 k.1).2 j)⟩
  · rw [show (fun i => PowerSeries.X * PowerSeries.C (Z i)) = T ∘ fun i => aux_sym_5491 * aux_sym_13 (Z i) from funext fun i => by simp [power_series_eq_lem_23, power_series_eq_of_complex_lem],
      ← (aux_sym_1573 (s := s) aux_sym_13).aux_eq_lem_8174, ← Matrix.map_mul]
    refine (aux_lem_167.2 ((a.and l.2).mono fun z k => ?_)).trans (map_zero T)
    obtain ⟨q, -, f, r⟩ := (aux_sym_4597 D s _ _ (aux_sym_1498.2 k.2)).2.2.1 _ (aux_lem_900 k.1.1)
    rw [map_zero, ← map_apply (f := ev z), Matrix.map_mul, (aux_sym_1573 (s := s) aux_sym_13).aux_eq_lem_8174, y, show F z * S = q * ex s.H (-(z • Z)) from
      (congrArg (· * S) r).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _ ((Matrix.mul_assoc _ _ _).trans
        ((congrArg _ e).trans (mul_one _))))), mul_assoc, show ev z ∘ (fun i => aux_sym_5491 * aux_sym_13 (Z i)) = z • Z from rfl, aux_eq_lem_7269 (.id ℂ) (by
        rw [aux_sym_8511, smul_pow, l.1, smul_zero]), mul_one, f i j o]
  · refine (eq_of_eventually_nhds_lem_4 (b := (ad s.H.L aux_sym_10665 (∑ j, aux_decl_316 (Ξ (g.t j)) • fun c => Ξ (g.A j c)) * Y) i j) (d.mono fun z k =>
      (k i j).deriv.trans ?_)).trans (congrFun₂ ((Matrix.map_mul (f := T)).trans ?_) i j)
    · rw [← map_apply (f := ev z), Matrix.map_mul, ← aux_eq_lem_10227, y, ← Matrix.mul_assoc, mul_apply, s.hH.2.1]
      congr! 5; funext c; simp only [Finset.sum_apply, Function.comp_apply, map_sum]; rfl
    · rw [← aux_eq_lem_10227]; congr 2; funext c
      simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (power_series_eq_lem_18 _)

end aux_sym_6671.aux_sym_5162.M
