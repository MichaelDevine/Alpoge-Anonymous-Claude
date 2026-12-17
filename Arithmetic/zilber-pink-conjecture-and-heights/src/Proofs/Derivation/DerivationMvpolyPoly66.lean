import Mathlib

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_5475.Q
open Filter Topology Polynomial

variable {d : Type}

def aux_sym_9773 (K : Subfield ℂ) (P : MvPolynomial d ℂ) : Prop := ∀ m, P.coeff m ∈ K
def mvpolyPolySubfieldDef_3 (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, aux_sym_9773 K (P.coeff n)
def ev (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ := (P.map (MvPolynomial.eval w)).eval y
def aux_sym_8837 [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ mvpolyPolySubfieldDef_3 K P ∧ ∀ᶠ w in 𝓝 a, ev P w (ψ w) = 0

variable {K : Subfield ℂ}
def up (d : Type) (K : Subfield ℂ) : MvPolynomial d K →+* MvPolynomial d ℂ := MvPolynomial.map K.subtype

theorem aux_lem_5275 : Function.Injective (up d K) := MvPolynomial.map_injective _ K.subtype.injective

theorem aux_iff_lem_728 {P : MvPolynomial d ℂ} : aux_sym_9773 K P ↔ P ∈ Set.range (up d K) := by
  refine ⟨fun h => ⟨∑ m ∈ P.support, MvPolynomial.monomial m ⟨_, h m⟩, ?_⟩, ?_⟩
  · simp [up, MvPolynomial.map_monomial]
  · rintro ⟨P, rfl⟩ m
    rw [up, MvPolynomial.coeff_map]
    exact (P.coeff m).2

theorem mvpoly_poly_iff_of_complex_lem_2 {P : Polynomial (MvPolynomial d ℂ)} : mvpolyPolySubfieldDef_3 K P ↔ ∃ P₀ : Polynomial (MvPolynomial d K), P₀.map (up d K) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => aux_iff_lem_728

theorem eval_eq_lem_123 (w : d → ℂ) (p : MvPolynomial d K) : MvPolynomial.eval w (up d K p) = MvPolynomial.aeval w p := by
  rw [up, MvPolynomial.eval_map]
  rfl

theorem aux_lem_27398 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (P : R[X]) (hP : P ≠ 0) :
    ∃ (Q u v : R[X]) (h : R) (n : ℕ), h ≠ 0 ∧ Q ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C h := by
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  haveI : CharZero F := charZero_of_injective_algebraMap inj
  have aux_sym_5879 := Polynomial.map_injective _ inj
  have cl : ∀ p : F[X], ∃ (b : R) (q : R[X]), b ≠ 0 ∧ q.map (algebraMap R F) = C (algebraMap R F b) * p := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    exact ⟨b, _, nonZeroDivisors.ne_zero hb, by rw [e, Algebra.smul_def]; rfl⟩
  obtain ⟨q, n, sq, -, s, hs⟩ := exists_squarefree_dvd_pow_of_ne_zero ((Polynomial.map_ne_zero_iff inj).2 hP)
  obtain ⟨x, y, hxy⟩ := (separable_def' q).1 (PerfectField.separable_iff_squarefree.2 sq)
  obtain ⟨b, Q, aux_sym_3389, hQ⟩ := cl q
  obtain ⟨c, S, c0, hS⟩ := cl s
  obtain ⟨e, X', e0, hX⟩ := cl x
  obtain ⟨f, Y', aux_sym_1305, hY⟩ := cl y
  refine ⟨C c * Q, C f * X', C e * Y', e * f * c * b, n + 1, by simp [*], mul_ne_zero (C_ne_zero.2 c0) fun k => ?_,
    n.succ_pos, ⟨S * Q * C (c ^ n * b ^ n), aux_sym_5879 ?_⟩, aux_sym_5879 ?_⟩
  · rw [k, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff _ inj).2 aux_sym_3389)) sq.ne_zero hQ.symm
  · simp only [Polynomial.map_pow, Polynomial.map_mul, map_C, hQ, hS, map_mul, map_pow]
    linear_combination (C (algebraMap R F c) ^ (n + 1) * C (algebraMap R F b) ^ (n + 1) * q) * hs
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hQ, hX, hY, map_mul, derivative_C_mul]
    linear_combination (C (algebraMap R F e) * C (algebraMap R F f) * C (algebraMap R F c) *
      C (algebraMap R F b)) * hxy

theorem mvpoly_poly_ne_zero_lem_27 {ι : Type} [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)) (hP : ∀ j, P j ≠ 0 ∧ mvpolyPolySubfieldDef_3 K (P j)) :
    ∃ (Q : ι → Polynomial (MvPolynomial d ℂ)) (h : MvPolynomial d ℂ), h ≠ 0 ∧ aux_sym_9773 K h ∧ ∀ j, (Q j).leadingCoeff ∣ h ∧
      mvpolyPolySubfieldDef_3 K (Q j) ∧ (∃ n, 0 < n ∧ P j ∣ Q j ^ n) ∧
      ∃ u v, mvpolyPolySubfieldDef_3 K u ∧ mvpolyPolySubfieldDef_3 K v ∧ u * Q j + v * derivative (Q j) = C h := by
  choose P₀ e using fun j => mvpoly_poly_iff_of_complex_lem_2.1 (hP j).2
  choose Q u v h n h0 aux_sym_9284 n0 aux_sym_3308 sp using fun j => aux_lem_27398 (P₀ j) fun k => (hP j).1 (by rw [← e, k, Polynomial.map_zero])
  refine ⟨fun j => (Q j).map (up d K), up d K (∏ j, h j * (Q j).leadingCoeff), (map_ne_zero_iff _ aux_lem_5275).2
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h0 j) (leadingCoeff_ne_zero.2 (aux_sym_9284 j))),
    aux_iff_lem_728.2 ⟨_, rfl⟩, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => h j * (Q j).leadingCoeff) (Finset.mem_univ j)
  refine ⟨?_, mvpoly_poly_iff_of_complex_lem_2.2 ⟨_, rfl⟩, ⟨n j, n0 j, ?_⟩, _, _, mvpoly_poly_iff_of_complex_lem_2.2 ⟨C ((Q j).leadingCoeff * c) * u j, rfl⟩,
    mvpoly_poly_iff_of_complex_lem_2.2 ⟨C ((Q j).leadingCoeff * c) * v j, rfl⟩, ?_⟩
  · rw [leadingCoeff_map_of_injective aux_lem_5275, hc]
    exact map_dvd _ ((dvd_mul_left _ _).mul_right _)
  · rw [← e, ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (aux_sym_3308 j)
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, ← map_C, hc, mul_assoc (h j),
      C_mul (a := h j), ← sp j]
    congr 1
    ring

def aux_sym_6527 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) y

theorem aux_eq_lem_1156 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ev (P.map (up d K)) w y = aux_sym_6527 P w y := by
  rw [ev, aux_sym_6527, Polynomial.map_map, eval_map]
  congr 1
  exact RingHom.ext (eval_eq_lem_123 w)

variable [Fintype d] {a : d → ℂ}

def aux_sym_7426 (K : Subfield ℂ) (a : d → ℂ) : MvPolynomial d K →+* Germ (𝓝 a) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun w => (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ))

theorem mvpoly_poly_iff_lem_5 {ψ : (d → ℂ) → ℂ} : aux_sym_8837 K a ψ ↔ AnalyticAt ℂ ψ a ∧ ∃ P : Polynomial (MvPolynomial d K), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, aux_sym_6527 P w (ψ w) = 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨P, h0, h1, h2⟩ => ?_, fun ⟨P, h0, h2⟩ =>
    ⟨_, (Polynomial.map_ne_zero_iff aux_lem_5275).2 h0, mvpoly_poly_iff_of_complex_lem_2.2 ⟨P, rfl⟩, by simpa only [aux_eq_lem_1156] using h2⟩⟩
  obtain ⟨P, rfl⟩ := mvpoly_poly_iff_of_complex_lem_2.1 h1
  exact ⟨P, fun k => h0 (by rw [k, Polynomial.map_zero]), by simpa only [aux_eq_lem_1156] using h2⟩

theorem mvpoly_complex_iff_lem_2 {ψ : (d → ℂ) → ℂ} : aux_sym_8837 K a ψ ↔ AnalyticAt ℂ ψ a ∧
    @IsAlgebraic (MvPolynomial d K) _ _ _ (aux_sym_7426 K a).toAlgebra (ψ : Germ (𝓝 a) ℂ) := by
  rw [mvpoly_poly_iff_lem_5]
  refine and_congr_right fun _ => exists_congr fun P => and_congr_right fun _ => ?_
  show _ ↔ P.eval₂ (aux_sym_7426 K a) (Germ.coeRingHom _ ψ) = Germ.coeRingHom (𝓝 a) 0
  rw [aux_sym_7426, ← hom_eval₂]
  refine Iff.trans ?_ Germ.coe_eq.symm
  refine eventually_congr (Eventually.of_forall fun w => Eq.congr_left ?_)
  exact (hom_eval₂ P (RingHom.pi fun w => ((MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) : MvPolynomial d K →+* ℂ))
    (Pi.evalRingHom (fun _ => ℂ) w) ψ).symm

theorem complex_aeval_of_mvpoly_lem_2 (p : MvPolynomial d K) (w : d → ℂ) : AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) w := by
  simp only [← eval_eq_lem_123]
  exact AnalyticOnNhd.eval_mvPolynomial _ w trivial

def aux_sym_1491 (K : Subfield ℂ) (a : d → ℂ) : Subring ((d → ℂ) → ℂ) where
  carrier := {ψ | aux_sym_8837 K a ψ}
  mul_mem' h k := by
    letI := (aux_sym_7426 K a).toAlgebra
    exact mvpoly_complex_iff_lem_2.2 ⟨h.1.mul k.1, (mvpoly_complex_iff_lem_2.1 h).2.mul (mvpoly_complex_iff_lem_2.1 k).2⟩
  add_mem' h k := by
    letI := (aux_sym_7426 K a).toAlgebra
    exact mvpoly_complex_iff_lem_2.2 ⟨h.1.add k.1, (mvpoly_complex_iff_lem_2.1 h).2.add (mvpoly_complex_iff_lem_2.1 k).2⟩
  neg_mem' h := by
    letI := (aux_sym_7426 K a).toAlgebra
    exact mvpoly_complex_iff_lem_2.2 ⟨h.1.neg, (mvpoly_complex_iff_lem_2.1 h).2.neg⟩
  one_mem' := by
    letI := (aux_sym_7426 K a).toAlgebra
    exact mvpoly_complex_iff_lem_2.2 ⟨analyticAt_const, isAlgebraic_one⟩
  zero_mem' := by
    letI := (aux_sym_7426 K a).toAlgebra
    exact mvpoly_complex_iff_lem_2.2 ⟨analyticAt_const, isAlgebraic_zero⟩

theorem mvpoly_aeval_mem_lem (p : MvPolynomial d K) : (fun w => MvPolynomial.aeval w p) ∈ aux_sym_1491 K a := by
  letI := (aux_sym_7426 K a).toAlgebra
  exact mvpoly_complex_iff_lem_2.2 ⟨complex_aeval_of_mvpoly_lem_2 p a, isAlgebraic_algebraMap p⟩

theorem mem_of_complex_nhds_lem {φ ψ : (d → ℂ) → ℂ} (h : φ ∈ aux_sym_1491 K a) (e : φ =ᶠ[𝓝 a] ψ) : ψ ∈ aux_sym_1491 K a :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ k => k.2 ▸ k.1⟩

theorem aux_lem_28899 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) (h0 : ψ a ≠ 0) : (fun w => (ψ w)⁻¹) ∈ aux_sym_1491 K a := by
  obtain ⟨h1, P, h2, h3⟩ := mvpoly_poly_iff_lem_5.1 h
  refine mvpoly_poly_iff_lem_5.2 ⟨h1.inv h0, P.reverse, by simpa using h2, ?_⟩
  filter_upwards [h3, h1.continuousAt.eventually_ne h0] with w aux_sym_5336 aux_sym_5555
  letI := invertibleOfNonzero aux_sym_5555
  exact (eval₂_reverse_eq_zero_iff _ (ψ w) P).2 aux_sym_5336

theorem mem_of_mvpoly_poly_lem_3 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) (P : Polynomial (MvPolynomial d K)) :
    (fun w => aux_sym_6527 P w (ψ w)) ∈ aux_sym_1491 K a := by
  have := sum_mem (S := aux_sym_1491 K a) (t := P.support) fun n _ => mul_mem (mvpoly_aeval_mem_lem (P.coeff n)) (pow_mem h n)
  convert this using 1
  funext w
  simp [aux_sym_6527, eval₂_eq_sum, Polynomial.sum]

theorem aux_lem_33101 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) (h0 : ψ a = 0) :
    ∀ᶠ w in 𝓝 a, ψ w = 0 := by
  obtain ⟨-, P, h2, h3⟩ := mvpoly_poly_iff_lem_5.1 h
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h2 0
  rw [C_0, sub_zero] at e hR
  have : aux_sym_6527 R a (ψ a) ≠ 0 := by
    rw [h0, aux_sym_6527, eval₂_at_zero]
    exact fun k => hR (X_dvd_iff.2 (ha.eq_zero_of_aeval_eq_zero _ k))
  filter_upwards [h3, (mem_of_mvpoly_poly_lem_3 h R).1.continuousAt.eventually_ne this] with w aux_sym_5336 aux_sym_5555
  rw [e, aux_sym_6527, eval₂_mul, eval₂_X_pow] at aux_sym_5336
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 aux_sym_5336).resolve_right aux_sym_5555)

theorem mvpoly_complex_eq_of_derivation_lem (p : MvPolynomial d K) (z : d → ℂ) (D : Derivation ℚ ℂ ℂ) (hD : ∀ t ∈ K, D t = 0) :
    D (MvPolynomial.aeval z p) = fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z fun i => D (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : D (algebraMap K ℂ c) = 0 := hD c c.2
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [fderiv_fun_add (complex_aeval_of_mvpoly_lem_2 p z).differentiableAt (complex_aeval_of_mvpoly_lem_2 q z).differentiableAt]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    rw [fderiv_fun_mul (complex_aeval_of_mvpoly_lem_2 p z).differentiableAt (differentiableAt_apply i z), (hasFDerivAt_apply i z).fderiv]
    rfl

theorem mvpoly_complex_mem_lem_6 [DecidableEq d] (p : MvPolynomial d K) (i : d) :
    (fun z => fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z (Pi.single i 1)) ∈ aux_sym_1491 K a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact mem_of_complex_nhds_lem (zero_mem (aux_sym_1491 K a)) (Eventually.of_forall fun z => by simp)
  | add p q hp hq =>
    refine mem_of_complex_nhds_lem (add_mem hp hq) (Eventually.of_forall fun z => ?_)
    simp only [map_add]
    rw [fderiv_fun_add (complex_aeval_of_mvpoly_lem_2 p z).differentiableAt (complex_aeval_of_mvpoly_lem_2 q z).differentiableAt]
    rfl
  | mul_X p j hp =>
    refine mem_of_complex_nhds_lem (add_mem (mvpoly_aeval_mem_lem (if j = i then p else 0)) (mul_mem (mvpoly_aeval_mem_lem (.X j)) hp))
      (Eventually.of_forall fun z => ?_)
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [fderiv_fun_mul (complex_aeval_of_mvpoly_lem_2 p z).differentiableAt (differentiableAt_apply j z), (hasFDerivAt_apply j z).fderiv]
    by_cases h : j = i <;> simp [h]

theorem aux_decl_49 (P : Polynomial (MvPolynomial d K)) {ψ : (d → ℂ) → ℂ} {z : d → ℂ} (h : DifferentiableAt ℂ ψ z)
    (t : d → ℂ) : fderiv ℂ (fun w => aux_sym_6527 P w (ψ w)) z t = aux_sym_6527 (derivative P) z (ψ z) * fderiv ℂ ψ z t +
      ∑ n ∈ P.support, ψ z ^ n * fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w (P.coeff n)) z t := by
  have e : (fun w => aux_sym_6527 P w (ψ w)) = fun w => ∑ n ∈ P.support, MvPolynomial.aeval w (P.coeff n) * ψ w ^ n := by
    funext w
    simp [aux_sym_6527, eval₂_eq_sum, Polynomial.sum]
  rw [e, (HasFDerivAt.fun_sum fun n _ => (complex_aeval_of_mvpoly_lem_2 (P.coeff n) z).differentiableAt.hasFDerivAt.fun_mul
    (h.hasFDerivAt.pow n)).fderiv]
  simp [aux_sym_6527, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem aeval_eq_of_derivation_lem_2 (P : Polynomial (MvPolynomial d K)) (z : d → ℂ) (y : ℂ) (D : Derivation ℚ ℂ ℂ) :
    D (aux_sym_6527 P z y) = aux_sym_6527 (derivative P) z y * D y + ∑ n ∈ P.support, y ^ n * D (MvPolynomial.aeval z (P.coeff n)) := by
  have e : aux_sym_6527 P z y = ∑ n ∈ P.support, MvPolynomial.aeval z (P.coeff n) * y ^ n := by
    simp [aux_sym_6527, eval₂_eq_sum, Polynomial.sum]
  rw [e]
  simp [aux_sym_6527, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem mvpoly_poly_ne_zero_of_complex_lem (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) :
    ∃ Q : Polynomial (MvPolynomial d K), aux_sym_6527 (derivative Q) a (ψ a) ≠ 0 ∧ ∀ᶠ w in 𝓝 a, aux_sym_6527 Q w (ψ w) = 0 := by
  obtain ⟨-, P, h2, h3⟩ := mvpoly_poly_iff_lem_5.1 h
  obtain ⟨Q, u, v, c, n, c0, -, -, ⟨s, hs⟩, e⟩ := aux_lem_27398 P h2
  have k : ∀ᶠ w in 𝓝 a, aux_sym_6527 Q w (ψ w) = 0 := h3.mono fun w k => by
    have := congrArg (fun R => aux_sym_6527 R w (ψ w)) hs
    simp only [aux_sym_6527, eval₂_mul, eval₂_pow] at this k ⊢
    rw [k, zero_mul] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨Q, fun aux_sym_5270 => c0 (ha.eq_zero_of_aeval_eq_zero _ ?_), k⟩
  have aux_sym_5336 := k.self_of_nhds
  have := congrArg (fun R => aux_sym_6527 R a (ψ a)) e
  simp only [aux_sym_6527, eval₂_mul, eval₂_add, eval₂_C] at this aux_sym_5270 aux_sym_5336
  rw [aux_sym_5270, aux_sym_5336, mul_zero, mul_zero, add_zero] at this
  exact this.symm

theorem complex_deriv_mem_lem_4 [DecidableEq d] (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) (i : d) :
    (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ aux_sym_1491 K a := by
  obtain ⟨Q, q0, aux_sym_1323⟩ := mvpoly_poly_ne_zero_of_complex_lem ha h
  refine mem_of_complex_nhds_lem (mul_mem (neg_mem (aux_lem_28899 (mem_of_mvpoly_poly_lem_3 h (derivative Q)) q0)) (sum_mem (t := Q.support) fun n _ =>
    mul_mem (pow_mem h n) (mvpoly_complex_mem_lem_6 (Q.coeff n) i))) ?_
  filter_upwards [aux_sym_1323.eventually_nhds, h.1.eventually_analyticAt, (mem_of_mvpoly_poly_lem_3 h _).1.continuousAt.eventually_ne q0]
    with w aux_sym_5336 aux_sym_5555 aux_sym_3657
  have := aux_decl_49 Q aux_sym_5555.differentiableAt (Pi.single i 1)
  rw [(show (fun w => aux_sym_6527 Q w (ψ w)) =ᶠ[𝓝 w] fun _ => 0 from aux_sym_5336).fderiv_eq] at this
  simp only [Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at this
  field_simp
  linear_combination this

theorem complex_deriv_eq_of_derivation_lem (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ aux_sym_1491 K a) (D : Derivation ℚ ℂ ℂ)
    (hD : ∀ t ∈ K, D t = 0) : D (ψ a) = fderiv ℂ ψ a fun i => D (a i) := by
  obtain ⟨Q, q0, aux_sym_1323⟩ := mvpoly_poly_ne_zero_of_complex_lem ha h
  have e1 := aux_decl_49 Q h.1.differentiableAt fun i => D (a i)
  have e2 := aeval_eq_of_derivation_lem_2 Q a (ψ a) D
  rw [(show (fun w => aux_sym_6527 Q w (ψ w)) =ᶠ[𝓝 a] fun _ => 0 from aux_sym_1323).fderiv_eq] at e1
  rw [aux_sym_1323.self_of_nhds, map_zero] at e2
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ← mvpoly_complex_eq_of_derivation_lem _ a D hD] at e1
  exact mul_left_cancel₀ q0 (by linear_combination e1 - e2)

theorem aux_lem_8863 {t : ℂ} (h : t ∈ K) : (fun _ => t) ∈ aux_sym_1491 K a := by
  exact mem_of_complex_nhds_lem (mvpoly_aeval_mem_lem (MvPolynomial.C (⟨t, h⟩ : K))) (Eventually.of_forall fun z => MvPolynomial.aeval_C _ _)

theorem aux_mem_lem_894 (i : d) : (fun w => w i) ∈ aux_sym_1491 K a := by simpa using mvpoly_aeval_mem_lem (K := K) (a := a) (MvPolynomial.X i)

end aux_sym_2832.aux_sym_5475.Q
