import Proofs.WittSubspace.SchemesCurvesNs588AbelianHeightsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ}

structure MatrixLinearNs948 (p : ℕ) (A : Type) [CommRing A] : Prop where
  matrix_linear_eq_zero_of_norm_lem_2 : ∀ k : ℕ, k ≠ 0 → IsRegular (k : A)
  p0 : p ≠ 0
  q : ∀ j, ∃ q : A, (j + 1)! • q = (p : A) ^ j
variable (p) in
def ArtinGaloisNs846 (k a : ℕ) (f : A⟦X⟧) : Prop := ∀ j ≤ k, (p : A) ^ j ∣ p ^ a * coeff j f
theorem ArtinGaloisNs846.mul {k a b : ℕ} {f g : A⟦X⟧} (h : ArtinGaloisNs846 p k a f) (h' : ArtinGaloisNs846 p k b g) : ArtinGaloisNs846 p k (a + b) (f * g) := fun j l => by
  rw [coeff_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun c e => ?_
  replace e : c.1 + c.2 = j := by simpa using e
  rw [← e, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (h _ (by omega)) (h' _ (by omega))
theorem ArtinGaloisNs846.complexAnalyticDef_6 {k a b : ℕ} {M N : Matrix n n A⟦X⟧} (h : ∀ i j, ArtinGaloisNs846 p k a (M i j)) (h' : ∀ i j, ArtinGaloisNs846 p k b (N i j)) (i j : n) :
    ArtinGaloisNs846 p k (a + b) ((M * N) i j) := fun c l => by
  rw [mul_apply, map_sum, Finset.mul_sum]; exact Finset.dvd_sum fun r _ => (h i r).mul (h' r j) c l
abbrev PolynomialRingsNs1006 (p : ℕ) : Subring A⟦X⟧ := (rescale (p : A)).range
theorem coeff_iff_lem_54 {f : A⟦X⟧} : f ∈ PolynomialRingsNs1006 p ↔ ∀ j, (p : A) ^ j ∣ coeff j f := ⟨fun ⟨g, e⟩ j => ⟨_, e ▸ coeff_rescale g _ j⟩, fun h => by
  choose g e using h
  exact ⟨mk g, PowerSeries.ext fun j => by rw [coeff_rescale, coeff_mk, e]⟩⟩
theorem ArtinGaloisNs846.convexMeasureDef_16 {f : A⟦X⟧} (h : f ∈ PolynomialRingsNs1006 p) (k : ℕ) : ArtinGaloisNs846 p k 0 f := fun j _ => (coeff_iff_lem_54.1 h j).mul_left _
theorem mvpoly_poly_deriv_eq_lem_92 (c a : A) : rescale c (C a) = C a := PowerSeries.ext fun j => by cases j <;> simp [coeff_rescale, coeff_C]
theorem matrix_linear_mem_lem_2516 (a : A) : C a ∈ PolynomialRingsNs1006 p := ⟨_, mvpoly_poly_deriv_eq_lem_92 _ a⟩
theorem matrix_mem_lem_160 (x : R →+* A) (f : R) : C.comp x f ∈ PolynomialRingsNs1006 p := matrix_linear_mem_lem_2516 _
omit [Fintype n] [DecidableEq n] in
theorem ArtinGaloisNs846.map {x : R →+* A⟦X⟧} (h : ∀ f, x f ∈ PolynomialRingsNs1006 p) (M : Matrix n n R) (k : ℕ) (i j : n) : ArtinGaloisNs846 p k 0 (M.map x i j) := .convexMeasureDef_16 (h _) k
namespace MatrixLinearNs948
variable (T : MatrixLinearNs948 p A)
def coreArithmeticDef_62 : CombinatoricsGraphNs812 A⟦X⟧ where
  J := (Ideal.span {X} ^ ·)
  haus _ := ideal_exists_lem_74
  tendsto_eq_lem_400 _ _ := sum_exists_of_ideal_lem_2
  matrix_linear_eq_zero_of_norm_lem_2 k a h := PowerSeries.ext fun j => (T.matrix_linear_eq_zero_of_norm_lem_2 _ k.succ_ne_zero).2 (by
    beta_reduce
    rw [← coeff_mul_C, map_natCast, cast_succ, h, map_zero, zero_mul])
  π := C (p : A) * X
  reg a h := PowerSeries.ext fun j => (T.matrix_linear_eq_zero_of_norm_lem_2 _ T.p0).1 (by
    simpa only [mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_zero, mul_zero] using congrArg (coeff (j + 1)) h)
  q j := C (T.q j).choose * X ^ j
  hq j := by rw [← smul_mul_assoc, ← map_nsmul, (T.q j).choose_spec, map_pow, mul_pow]
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 k := cofinite_eq_atTop ▸ (eventually_ge_atTop k).mono fun j l =>
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j))
theorem core_arithmetic_eq_lem_154 (T' : MatrixLinearNs948 p S) (f : A →+* S) : T.coreArithmeticDef_62.ConvexMeasureGenNs T'.coreArithmeticDef_62 (CombinatoricsGraphNs812.matrixLinearDef_1292 (PowerSeries.map f)) := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19464 _ (fun k z => by
  simp only [coreArithmeticDef_62, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact fun h => by simpa using map_dvd (PowerSeries.map f) h) (by simp [coreArithmeticDef_62])
include T in
theorem val_iff_lem_160 {a b c k : ℕ} {z : A} (h : (p : A) ^ k ∣ p ^ a * z) (l : a + c ≤ b + k) : (p : A) ^ c ∣ p ^ b * z := by
  obtain ⟨w, e⟩ := h
  exact ⟨p ^ (b + k - (a + c)) * w, ((T.matrix_linear_eq_zero_of_norm_lem_2 _ T.p0).pow a).1 (by
    beta_reduce
    rw [mul_left_comm, e, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, add_tsub_cancel_of_le l])⟩
variable {u : Fin m → A⟦X⟧} {a : (Fin m → ℕ) → A⟦X⟧}
theorem coe (j : ℕ) : ∀ᶠ s in atTop, coeff j (T.coreArithmeticDef_62.S u a) = ∑ I ∈ s, coeff j (T.coreArithmeticDef_62.co I * (CombinatoricsGraphNs812.mvpolyPolyDef_182 u I * a I)) :=
  (T.coreArithmeticDef_62.WittSubspaceNs628 u a (j + 1)).mono fun s h => by
    rw [← map_sum, ← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.span_singleton_pow (X : A⟦X⟧) _ ▸ h)) j j.lt_succ_self
theorem term (I : Fin m → ℕ) (z : A⟦X⟧) :
    T.coreArithmeticDef_62.co I * (CombinatoricsGraphNs812.mvpolyPolyDef_182 u I * (∏ i, (I i)!) • z) = CombinatoricsGraphNs812.mvpolyPolyDef_182 (fun i => T.coreArithmeticDef_62.π * u i) I * z := by
  rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, CombinatoricsGraphNs812.matrix_linear_eq_lem_10524, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc, CombinatoricsGraphNs812.mvpolyPolyDef_182, CombinatoricsGraphNs812.mvpolyPolyDef_182,
    ← Finset.prod_mul_distrib]
  simp only [mul_pow]
theorem submodule_mem_lem_284 {k b g : ℕ} (hu : ∀ i, T.coreArithmeticDef_62.π * u i ∈ PolynomialRingsNs1006 p ∧ (p : A⟦X⟧) ^ g ∣ T.coreArithmeticDef_62.π * u i) (h : ∀ I, ∑ i, I i ≤ k →
    ∃ Q ∈ PolynomialRingsNs1006 p, p ^ (b + (g * ∑ i, I i - k)) • a I = (∏ i, (I i)!) • Q) : ArtinGaloisNs846 p k b (T.coreArithmeticDef_62.S u a) := fun j l => by
  obtain ⟨s, e⟩ := (T.coe (u := u) (a := a) j).exists
  rw [e, Finset.mul_sum]
  refine Finset.dvd_sum fun I _ => ?_
  have d : ∀ r, (∀ i, r ∣ T.coreArithmeticDef_62.π * u i) → r ^ ∑ i, I i ∣ CombinatoricsGraphNs812.mvpolyPolyDef_182 (fun i => T.coreArithmeticDef_62.π * u i) I := fun r t => by
    rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (t i) _
  by_cases c : ∑ i, I i ≤ j
  · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h I (c.trans l)
    have := congrArg (coeff j) (T.term (u := u) I Q)
    rw [← core_arithmetic_exists_lem_182, mul_smul_comm, mul_smul_comm, map_nsmul, nsmul_eq_mul, cast_pow] at this
    by_cases o : g * ∑ i, I i ≤ j
    · exact T.val_iff_lem_160 (this ▸ coeff_iff_lem_54.1 (mul_mem (prod_mem fun i _ => pow_mem (hu i).1 _) witt_subspace_eq_lem_336) j) (by omega)
    · obtain ⟨w, t⟩ := (d _ fun i => (hu i).2).mul_right Q
      rw [t, ← pow_mul, ← map_natCast (C (R := A)), ← map_pow, coeff_C_mul] at this
      exact T.val_iff_lem_160 ⟨_, this⟩ (by omega)
  · have := congrArg (coeff j) (T.term (u := u) I (a I))
    rw [X_pow_dvd_iff.1 ((d X fun i => (dvd_mul_left _ _).mul_right _).mul_right _) j (by omega), mul_smul_comm,
      mul_smul_comm, map_nsmul, nsmul_eq_mul] at this
    rw [(T.matrix_linear_eq_zero_of_norm_lem_2 _ (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _)).1 (this.trans (mul_zero _).symm), mul_zero]
    exact dvd_zero _
variable (c : ArtinGaloisNs2926 R n m) {t : Fin m → R} (e : SchemesCurvesNs856 p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
include e dt
theorem ideal_mem_lem_24 (x : R →+* A) (hu : ∀ i, u i ∈ PolynomialRingsNs1006 p) (f : R) : c.polynomial_rings_eq_lem_72 T.coreArithmeticDef_62 (C.comp x) u f ∈ PolynomialRingsNs1006 p := coeff_iff_lem_54.2 fun j => by
  choose w hw using hu
  let N : Ideal A⟦X⟧ := .span {(p : A⟦X⟧) ^ j, X ^ (j + 1)}
  let I : Ideal (A⟦X⟧ ⧸ N) := .span {(p : A⟦X⟧ ⧸ N), Ideal.Quotient.mk N X}
  have := witt_subspace_eq_of_ideal_lem_14 (I := I) ((Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (by simp))).2 (Ideal.span_le.2
    (Set.pair_subset (mem_nilradical.2 ⟨j, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))⟩)
      (mem_nilradical.2 ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr rfl))⟩))))
  have polynomial_rings_eq_lem_4420 : (p : A⟦X⟧ ⧸ N) ∈ I := Ideal.subset_span (.inl rfl)
  have coreArithmeticDef_1572 : ∀ z, Ideal.Quotient.mk N (X * z) ∈ I := fun z => map_mul (Ideal.Quotient.mk N) X z ▸
    I.mul_mem_right _ (Ideal.subset_span (.inr rfl))
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := e _ I this polynomial_rings_eq_lem_4420 ((Ideal.Quotient.mk N).comp (C.comp x))
    (fun i => Ideal.Quotient.mk N (C (x (t i)) + X * w i)) fun i => by simpa using coreArithmeticDef_1572 _
  let ρ := Ideal.quotientMap (I := N) N (rescale (p : A)) (Ideal.span_le.2 (Set.pair_subset
    (Ideal.subset_span (.inl (by simp))) (Ideal.mem_span_pair.2 ⟨0, C (p : A) ^ (j + 1), by simp [mul_pow]⟩)))
  have r : ∀ z, ρ (Ideal.Quotient.mk N z) = Ideal.Quotient.mk N (rescale (p : A) z) := fun _ => rfl
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (τ f)
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq.1 ((DFunLike.congr_fun (e.ext polynomial_rings_eq_lem_4420
    (x' := (Ideal.Quotient.mk N).comp (c.polynomial_rings_eq_lem_72 T.coreArithmeticDef_62 (C.comp x) u)) (x := ρ.comp τ) (fun f => by
      obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (t1 f)
      obtain ⟨y, k⟩ := (c.ideal_matrix_sum_exists_lem T.coreArithmeticDef_62 (C.comp x) u).1 f
      rw [RingHom.comp_apply, RingHom.comp_apply, eq_add_of_sub_eq k, eq_add_of_sub_eq h.symm]
      simp only [RingHom.comp_apply, map_add, map_mul, r, mvpoly_poly_deriv_eq_lem_92, rescale_X, add_sub_add_right_eq_sub, map_natCast, coreArithmeticDef_62,
        mul_assoc]
      exact sub_mem (I.mul_mem_right _ polynomial_rings_eq_lem_4420) (add_mem (I.mul_mem_left _ polynomial_rings_eq_lem_4420) (I.mul_mem_left _ (I.mul_mem_right _ polynomial_rings_eq_lem_4420))))
    fun i => by simp only [RingHom.comp_apply, t2, r, c.core_arithmetic_eq_lem_3942 _ _ _ dt, map_add (rescale _), map_mul (rescale _), mvpoly_poly_deriv_eq_lem_92,
      rescale_X, hw]; rfl) f).trans ((congrArg ρ hz.symm).trans (r z))))
  rw [eq_add_of_sub_eq h.symm, map_add, map_add, coeff_rescale, ← map_natCast (C (R := A)), ← map_pow, coeff_mul_C,
    X_pow_dvd_iff.1 (dvd_mul_left (X ^ (j + 1)) b) j j.lt_succ_self, add_zero]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
theorem convexMeasureDef_12 (x : R →+* A) (hu : ∀ i, u i ∈ PolynomialRingsNs1006 p) {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) : ∃ v : Fin m → A⟦X⟧, ∀ k,
    c.polynomial_rings_eq_lem_72 T.coreArithmeticDef_62 (C.comp x) u (ψ (t k)) = C.comp x (ψ (t k)) + T.coreArithmeticDef_62.π * v k ∧ T.coreArithmeticDef_62.π * v k ∈ PolynomialRingsNs1006 p ∧ (p : A⟦X⟧) ^ 2 ∣ T.coreArithmeticDef_62.π * v k := by
  have d := fun f => Dvd.dvd.trans (a := (p : A⟦X⟧)) ⟨X, by simp [coreArithmeticDef_62]⟩ ((c.ideal_matrix_sum_exists_lem T.coreArithmeticDef_62 (C.comp x) u).1 f)
  choose v core_arithmetic_eq_lem_15176 using fun k => (c.ideal_matrix_sum_exists_lem T.coreArithmeticDef_62 (C.comp x) u).1 (ψ (t k))
  refine ⟨v, fun k => ⟨eq_add_of_sub_eq' (core_arithmetic_eq_lem_15176 k), core_arithmetic_eq_lem_15176 k ▸ sub_mem (T.ideal_mem_lem_24 c e dt x hu _) (matrix_linear_mem_lem_2516 _), core_arithmetic_eq_lem_15176 k ▸ ?_⟩⟩
  obtain ⟨g, h⟩ := l (t k)
  rw [eq_add_of_sub_eq h, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, add_sub_add_comm, ← mul_sub, map_pow,
    map_pow]
  exact dvd_add (sq (p : A⟦X⟧) ▸ mul_dvd_mul_left _ (d g)) (by simpa using dvd_sub_pow_of_dvd_sub (d (t k)) 1)
end MatrixLinearNs948
variable (p) in
def ArtinGaloisNs2926.ArtinGaloisNs2372 (c : ArtinGaloisNs2926 R n m) (k a : ℕ) : Prop := ∀ I, ∑ i, I i = k → ∀ i j, ∃ Q, p ^ a • c.mvpoly_poly_ideal_eq_zero_lem_10 (abs_sum_exists_of_deg_lem I) i j = (∏ i, (I i)!) • Q
theorem ArtinGaloisNs2926.ArtinGaloisNs2372.mono {c : ArtinGaloisNs2926 R n m} {k a b : ℕ} (h : c.ArtinGaloisNs2372 p k a) (l : a ≤ b) : c.ArtinGaloisNs2372 p k b := fun I e i j => (h I e i j).elim
  fun Q t => ⟨p ^ (b - a) • Q, by rw [smul_comm, ← t, smul_smul, ← pow_add, tsub_add_cancel_of_le l]⟩
theorem MatrixLinearNs948.matrix_linear_prop_lem_472 (T : MatrixLinearNs948 p A) (c : ArtinGaloisNs2926 R n m) {u : Fin m → A⟦X⟧} {x : R →+* A⟦X⟧} {k b g : ℕ} (hx : ∀ f, x f ∈ PolynomialRingsNs1006 p)
    (hu : ∀ i, T.coreArithmeticDef_62.π * u i ∈ PolynomialRingsNs1006 p ∧ (p : A⟦X⟧) ^ g ∣ T.coreArithmeticDef_62.π * u i) (h : ∀ l ≤ k, c.ArtinGaloisNs2372 p l (b + (g * l - k))) (i j : n) :
    ArtinGaloisNs846 p k b (c.Y T.coreArithmeticDef_62 x u i j) := c.witt_subspace_eq_lem_2884 T.coreArithmeticDef_62 x u i j ▸ T.submodule_mem_lem_284 hu fun I l => (h _ l I rfl i j).elim fun Q t =>
  ⟨x Q, hx Q, by rw [← map_nsmul, t, map_nsmul]⟩
theorem MatrixLinearNs948.co (T : MatrixLinearNs948 p R) (I : Fin m → ℕ) : ∃ q : R, (∏ i, (I i)!) • q = (p : R) ^ ∑ i, I i := by
  choose q s using fun j => show ∃ q : R, j ! • q = (p : R) ^ j by
    cases j with
    | zero => simp
    | succ j => exact (T.q j).elim fun q s => ⟨p * q, by rw [← mul_smul_comm, s, _root_.pow_succ']⟩
  exact ⟨_, by rw [← Finset.prod_smul _ _ fun i => q (I i), ← Finset.prod_pow_eq_pow_sum]; simp only [s]⟩
theorem MatrixLinearNs948.matrix_linear_eq_lem_120 (T : MatrixLinearNs948 p R) : MatrixLinearNs948 p (MvPolynomial (Fin m) R) := ⟨fun k z => (Commute.isRegular_iff (.all _)).2 fun a b s =>
    MvPolynomial.ext _ _ fun I => (T.matrix_linear_eq_zero_of_norm_lem_2 k z).1 (by
      simpa only [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul] using congrArg (·.coeff I) s),
  T.p0, fun j => (T.q j).elim fun q s => ⟨.C q, by rw [← map_nsmul, s, map_pow, map_natCast]⟩⟩
theorem MatrixLinearNs948.core_arithmetic_eq_lem_110 (T : MatrixLinearNs948 p R) {a : (Fin m → ℕ) → R} {b : ℕ} (I : Fin m → ℕ) (h : (p : MvPolynomial (Fin m) R) ^ ∑ i, I i ∣
    p ^ b • coeff (∑ i, I i) (T.matrix_linear_eq_lem_120.coreArithmeticDef_62.S (fun i => C (.X i)) fun I => C.comp MvPolynomial.C (a I))) :
    ∃ Q, p ^ b • a I = (∏ i, (I i)!) • Q := by
  choose co hc using T.co (m := m)
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ((T.matrix_linear_eq_lem_120.coe (u := fun i => C (.X i)) (a := fun I => C.comp MvPolynomial.C (a I))
    (∑ i, I i)).and (eventually_ge_atTop {I})).exists
  have k : ∀ K, T.matrix_linear_eq_lem_120.coreArithmeticDef_62.co K * (CombinatoricsGraphNs812.mvpolyPolyDef_182 (fun i => C (.X i)) K * C.comp MvPolynomial.C (a K)) =
      C (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm K) (co K * a K)) * X ^ ∑ i, K i := fun K => by
    rw [T.matrix_linear_eq_lem_120.coreArithmeticDef_62.matrix_linear_eq_lem_3186 (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _) ((T.matrix_linear_eq_lem_120.coreArithmeticDef_62.matrix_linear_eq_lem_10524 K).trans
      (show _ = _ • (C (MvPolynomial.C (co K)) * X ^ ∑ i, K i) by
        rw [← smul_mul_assoc, ← map_nsmul, ← map_nsmul, hc]; simp [MatrixLinearNs948.coreArithmeticDef_62, mul_pow]))]
    simp [MvPolynomial.monomial_eq, CombinatoricsGraphNs812.mvpolyPolyDef_182, Finsupp.prod_fintype]
    ring
  rw [matrix_linear_mem_lem_1776, ← cast_pow, ← nsmul_eq_mul] at hw
  replace hw := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm I)) hw
  beta_reduce at hw
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem I
    (matrix_linear_ne_zero_lem_38 (Finset.mem_singleton_self I)) fun K _ o => by
      rw [k, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [o], k, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
    MvPolynomial.coeff_monomial, if_pos rfl] at hw
  exact ⟨_, ((T.matrix_linear_eq_zero_of_norm_lem_2 _ T.p0).pow (∑ i, I i)).1 (by
    beta_reduce
    rw [mul_smul_comm (∏ i, _), ← cast_pow p (∑ i, I i), ← nsmul_eq_mul _ (w.coeff _), ← hw, cast_pow, ← hc,
      smul_mul_assoc, mul_smul_comm])⟩
theorem sum_mem_of_ideal_lem_10 (T : MatrixLinearNs948 p R) (c : ArtinGaloisNs2926 R n m) {t : Fin m → R} (e : SchemesCurvesNs856 p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
    {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) (h : ∀ i f, c.d i (ψ f) = ∑ k, c.d i (ψ (t k)) * ψ (c.d k f))
    {G G' : Matrix n n R} (fl : ∀ i, G.map (c.d i) + G * c.B i = (∑ k, c.d i (ψ (t k)) • (c.B k).map ψ) * G)
    (g : G' * G = p ^ 2 • 1) (E : ℕ) (PolynomialRingsNs1206 : 0 < E) (k : ℕ) : c.ArtinGaloisNs2372 p k (8 * E + k / E) := by
  have step : ∀ k a, (∀ l ≤ k, c.ArtinGaloisNs2372 p l (a + (2 * l - k))) → c.ArtinGaloisNs2372 p k (a + 2) := by
    rintro _ a s I rfl i j
    refine T.core_arithmetic_eq_lem_110 (a := fun I => c.mvpoly_poly_ideal_eq_zero_lem_10 (abs_sum_exists_of_deg_lem I) i j) I ?_
    rw [← c.witt_subspace_eq_lem_2884]
    have hu : ∀ i : Fin m, C (MvPolynomial.X (R := R) i) ∈ PolynomialRingsNs1006 p := fun _ => matrix_linear_mem_lem_2516 _
    generalize T.matrix_linear_eq_lem_120 = T', MvPolynomial.C (σ := Fin m) (R := R) = x
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := T'.convexMeasureDef_12 c e dt x hu l
    have := ArtinGaloisNs846.complexAnalyticDef_6 (ArtinGaloisNs846.map (T'.ideal_mem_lem_24 c e dt x hu) G' _) (ArtinGaloisNs846.complexAnalyticDef_6 (T'.matrix_linear_prop_lem_472 c (x := (C.comp x).comp ψ) (matrix_mem_lem_160 (x.comp ψ))
      (fun k => (core_arithmetic_eq_lem_15176 k).2) s) (ArtinGaloisNs846.map (matrix_mem_lem_160 x) G _)) i j _ le_rfl
    rwa [(c.polynomial_rings_eq_of_mvpoly_poly_lem_4 c ψ _ h fl fun k => (core_arithmetic_eq_lem_15176 k).1).2, ← mul_assoc, ← Matrix.map_mul, g, ← RingHom.mapMatrix_apply, map_nsmul, map_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, map_nsmul, zero_add, add_zero, ← cast_pow p a, ← nsmul_eq_mul, smul_smul,
      ← pow_add] at this
  have b : ∀ k, c.ArtinGaloisNs2372 p k k := by
    rintro _ I rfl i j
    exact (T.co I).elim fun q s => ⟨q * _, by rw [← smul_mul_assoc, s, nsmul_eq_mul, cast_pow]⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases o : k ≤ 8 * E
    · exact (b k).mono (le_add_right o)
    refine (step k (8 * E + k / E - 2) fun l s => ?_).mono (by generalize k / E = a; omega)
    rcases s.eq_or_lt with rfl | s
    · exact (b l).mono (by omega)
    refine (ih l s).mono ?_
    have := Nat.div_le_div_right (c := E) s.le
    by_cases r : l + 2 * E ≤ k
    · have := Nat.div_le_div_right (c := E) r
      rw [Nat.add_mul_div_right _ _ PolynomialRingsNs1206] at this
      omega
    · omega

end PureShimura.SchemesCurvesNs588
