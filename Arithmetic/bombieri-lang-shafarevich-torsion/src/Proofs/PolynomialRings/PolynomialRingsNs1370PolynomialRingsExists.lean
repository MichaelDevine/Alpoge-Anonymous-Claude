import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin (2 + 1) → Ω}

theorem polynomial_rings_exists_lem_574 {a : Ω} (ha : a ∈ adjoin κ (linear_recurrence_le_lem x)) : ∃ (A B : MatrixLinearNs2040 κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
    aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  have z : ∃ (A B : MatrixLinearNs2040 κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ aeval x B ≠ 0 ∧ 0 = aeval x A / aeval x B :=
    ⟨0, 1, 0, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction ha using adjoin_induction with
  | mem a h =>
    obtain ⟨i, j, rfl⟩ := h
    by_cases e : x j = 0
    exacts [by rwa [e, div_zero], ⟨X i, X j, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using e, by simp⟩]
  | algebraMap c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩ := h'
    exact ⟨A * B' + B * A', B * B', _, (a1.mul polynomial_rings_eq_lem_4406).add (a2.mul mvpoly_poly_eq_lem_1986), a2.mul polynomial_rings_eq_lem_4406, by simp [a3, polynomial_rings_eq_lem_3516], by simp [div_add_div _ _ a3 polynomial_rings_eq_lem_3516]⟩
  | inv a _ h =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    by_cases e : aeval x A = 0
    exacts [by rwa [e, zero_div, _root_.inv_zero], ⟨B, A, m, a2, a1, e, inv_div _ _⟩]
  | mul a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩ := h'
    exact ⟨A * A', B * B', _, a1.mul mvpoly_poly_eq_lem_1986, a2.mul polynomial_rings_eq_lem_4406, by simp [a3, polynomial_rings_eq_lem_3516], by simp [div_mul_div_comm]⟩
theorem prime_tot_deg_ne_zero_lem {a : Ω} (ha : a ∈ adjoin κ (linear_recurrence_le_lem x)) (a0 : a ≠ 0) : ∃ A B : MatrixLinearNs2040 κ 2, PolynomialRingsNs232 A ∧ PolynomialRingsNs232 B ∧
    A.totalDegree = B.totalDegree ∧ IsRelPrime A B ∧ aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := polynomial_rings_exists_lem_574 ha
  have PolynomialRingsNs498 : A ≠ 0 := fun e => a0 (by simp [e])
  have constantZero : B ≠ 0 := fun e => a3 (by simp [e])
  obtain ⟨A, B, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A PolynomialRingsNs498 B
  have e := (a1.totalDegree PolynomialRingsNs498).trans (a2.totalDegree constantZero).symm
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul PolynomialRingsNs498) (right_ne_zero_of_mul PolynomialRingsNs498),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul constantZero) (right_ne_zero_of_mul constantZero)] at e
  rw [map_mul] at a3
  exact ⟨A, B, (PolynomialRingsNs232.tot_deg_eq_lem_24 a1 PolynomialRingsNs498).1.polynomial_rings_eq_lem_88 (dvd_mul_left _ _), (PolynomialRingsNs232.tot_deg_eq_lem_24 a2 constantZero).1.polynomial_rings_eq_lem_88 (dvd_mul_left _ _),
    add_left_cancel e, h, right_ne_zero_of_mul a3, by rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul a3)]⟩
theorem polynomial_rings_mem_lem_222 {A B : MatrixLinearNs2040 κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (h : x 0 ≠ 0) :
    aeval x A / aeval x B ∈ adjoin κ (linear_recurrence_le_lem x) := by
  have k : ∀ P : MatrixLinearNs2040 κ 2, aeval ((x 0)⁻¹ • x) P ∈ adjoin κ (linear_recurrence_le_lem x) := fun P => (Algebra.adjoin_le (S := (adjoin κ (linear_recurrence_le_lem x)).toSubalgebra)
    (Set.range_subset_iff.2 fun i => subset_adjoin κ (linear_recurrence_le_lem x) ⟨i, 0, (div_eq_inv_mul _ _).symm⟩))
      ((Algebra.adjoin_range_eq_range_aeval κ ((x 0)⁻¹ • x)).ge ⟨P, rfl⟩)
  rw [← mul_div_mul_left _ _ (pow_ne_zero m (inv_ne_zero h)), ← matrix_linear_eq_lem_5798 hA, ← matrix_linear_eq_lem_5798 hB]
  exact div_mem (k A) (k B)
variable [IsAlgClosed κ]
theorem deg_exists_lem_12 {a : Ω} (h : IsAlgebraic κ a) : ∃ c, algebraMap κ Ω c = a := minpoly.mem_range_of_degree_eq_one κ a
  (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral))
theorem polynomial_rings_ne_zero_lem_206 {A : MatrixLinearNs2040 κ 2} {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : ∃ p : Fin (2 + 1) → κ, p 0 = 1 ∧ aeval p A ≠ 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 fun e => mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext e)
  rw [map_zero, map_mul, eval_X, mul_eq_zero, not_or] at hp
  exact ⟨(p 0)⁻¹ • p, inv_mul_cancel₀ hp.1, by rw [matrix_linear_eq_lem_5798 h]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.1)) hp.2⟩
theorem prime_ne_zero_lem_24 {P Q : MatrixLinearNs2040 κ 2} {m : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (CoreArithmeticNs3418 : Q ≠ 0) (h : ∀ c, P ≠ C c * Q) :
    ∃ θ : MatrixLinearNs2040 κ 2 →ₐ[κ] RatFunc κ, θ Q ≠ 0 ∧ Transcendental κ (θ P / θ Q) ∧
      ∀ A B, PolynomialRingsNs232 A → PolynomialRingsNs232 B → IsRelPrime A B → θ A ≠ 0 ∨ θ B ≠ 0 := by
  obtain ⟨p, p0, hp⟩ := polynomial_rings_ne_zero_lem_206 hQ CoreArithmeticNs3418
  obtain ⟨p', h_ne_zero_hyp_1878, hp'⟩ := polynomial_rings_ne_zero_lem_206 ((hP.sub (hQ.C_mul (aeval p P / aeval p Q))).mul ((isHomogeneous_X κ 1).sub
    ((isHomogeneous_X κ 0).C_mul (p 1)))) (mul_ne_zero (sub_ne_zero.2 (h _)) fun e => by
      simpa using congrArg (eval (Pi.single 1 1)) e)
  simp only [map_mul, map_sub, aeval_C, aeval_X, h_ne_zero_hyp_1878, mul_one, Algebra.algebraMap_self, RingHom.id_apply, mul_ne_zero_iff] at hp'
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => Polynomial.C (p' i - p i) * Polynomial.X + Polynomial.C (p i) := ⟨_, rfl⟩
  have e0 : ∀ A, Polynomial.aeval (0 : κ) (aeval y A) = aeval p A := fun A => by rw [comp_aeval_apply]; simp [hy]
  have e1 : ∀ A, Polynomial.aeval (1 : κ) (aeval y A) = aeval p' A := fun A => by rw [comp_aeval_apply]; simp [hy]
  let j := IsScalarTower.toAlgHom κ (Polynomial κ) (RatFunc κ)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have q0 : j (aeval y Q) ≠ 0 := (map_ne_zero_iff _ inj).2 fun e => hp (by rw [← e0, e, map_zero])
  refine ⟨j.comp (aeval y), q0, fun e => ?_, fun A B a b c => by_contra fun e => ?_⟩
  · obtain ⟨c, hc⟩ := deg_exists_lem_12 e
    have : algebraMap κ _ c * aeval y Q = aeval y P := inj (by rw [map_mul, j.commutes]; exact (eq_div_iff q0).1 hc)
    have a0 := congrArg (Polynomial.aeval (0 : κ)) this
    have a1 := congrArg (Polynomial.aeval (1 : κ)) this
    rw [map_mul, AlgHom.commutes] at a0 a1
    rw [e0, e0] at a0
    rw [e1, e1] at a1
    exact hp'.1 (by rw [← a0, ← a1, mul_div_cancel_right₀ _ hp, sub_self])
  · obtain ⟨ρ, U, V, IsCoreArithmeticExistsPred468, hρ⟩ := elim a b c 0 1 (by decide)
    have a' : aeval y A = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).1)
    have b' : aeval y B = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).2)
    have : Polynomial.aeval (y 1) ρ = aeval y U * aeval y A + aeval y V * aeval y B := hρ _ y (by simp [hy, p0, h_ne_zero_hyp_1878])
    obtain ⟨c, hc⟩ := deg_exists_lem_12 (κ := κ) (a := j (y 1)) ⟨ρ, IsCoreArithmeticExistsPred468, by rw [Polynomial.aeval_algHom_apply, this, a', b']; simp⟩
    have := congrArg (·.coeff 1) (inj ((j.commutes c).trans hc))
    exact hp'.2 (by simpa [hy, Polynomial.coeff_C] using this.symm)
theorem polynomial_rings_exists_lem_692 (hx : AlgebraicIndependent κ x) {u : Ω} (hu : u ∈ adjoin κ (linear_recurrence_le_lem x)) (core_arithmetic_eq_lem_19620 : Transcendental κ u)
    (L : IntermediateField κ Ω) (hL : ∀ a ∈ L, a ∈ adjoin κ (linear_recurrence_le_lem x) ∧ IsAlgebraic κ⟮u⟯ a) : ∃ w ∈ L, L ≤ κ⟮w⟯ := by
  obtain ⟨P, Q, m, hP, hQ, CoreArithmeticNs3418, rfl⟩ := polynomial_rings_exists_lem_574 hu
  obtain ⟨θ, t1, t2, matrix_linear_le_lem_2088⟩ := prime_ne_zero_lem_24 hP hQ (fun e => CoreArithmeticNs3418 (by simp [e])) fun c e => core_arithmetic_eq_lem_19620 (by
    rw [e, map_mul, mul_div_cancel_right₀ _ CoreArithmeticNs3418, aeval_C]; exact isAlgebraic_algebraMap c)
  have := RingHom.ker_isPrime θ
  have n0 : ∀ B : (RingHom.ker θ).primeCompl, aeval x B.1 ≠ 0 := fun B e => B.2 (((map_eq_zero_iff _ hx).1 e).symm ▸ zero_mem _)
  let j : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] Ω :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := aeval x) fun B => (n0 B).isUnit
  let e : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] RatFunc κ :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := θ) fun B => Ne.isUnit B.2
  have hj : ∀ A B, j (IsLocalization.mk' _ A B) = aeval x A / aeval x B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ (n0 B)).symm
  have he : ∀ A B, e (IsLocalization.mk' _ A B) = θ A / θ B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ B.2).symm
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    rw [(map_eq_zero_iff _ hx).1 ((div_eq_zero_iff.1 ((hj A B).symm.trans hz)).resolve_right (n0 B)), IsLocalization.mk'_zero]
  have core_arithmetic_iff_lem_206 : ∀ z, e z ≠ 0 → (j z)⁻¹ ∈ j.range := fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    exact ⟨IsLocalization.mk' _ B.1 ⟨A, (div_ne_zero_iff.1 (he A B ▸ hz)).1⟩, (hj _ _).trans (by rw [hj, inv_div])⟩
  let S : Subalgebra κ⟮aeval x P / aeval x Q⟯ Ω := ⟨j.range.toSubsemiring, fun a => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 a.2
    change a.1 ∈ j.range
    rw [h, ← hj P ⟨Q, t1⟩, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, div_eq_mul_inv]
    refine (eq_or_ne s 0).elim (fun e => by simp [e]) fun s0 => mul_mem ⟨_, rfl⟩ (core_arithmetic_iff_lem_206 _ fun z => t2 ⟨s, s0, ?_⟩)
    rwa [← Polynomial.aeval_algHom_apply, he] at z⟩
  have le : L.toSubalgebra ≤ j.range := fun a ha => (eq_or_ne a 0).elim (fun e => e.symm ▸ zero_mem _) fun a0 => by
    obtain ⟨A, B, a1, a2, -, a3, -, polynomial_rings_le_lem_1128⟩ := prime_tot_deg_ne_zero_lem (hL a ha).1 a0
    rcases matrix_linear_le_lem_2088 A B a1 a2 a3 with h | h
    · exact inv_inv a ▸ S.inv_mem_of_algebraic (x := ⟨a⁻¹, _, (hj B ⟨A, h⟩).trans (by rw [polynomial_rings_le_lem_1128, inv_div])⟩) (hL a ha).2.inv
    · exact ⟨_, (hj A ⟨B, h⟩).trans polynomial_rings_le_lem_1128.symm⟩
  let g : L →ₐ[κ] RatFunc κ := (e.comp (AlgEquiv.ofInjective j inj).symm.toAlgHom).comp (Subalgebra.inclusion le)
  have IsSubmoduleAbsExistsPred58 := RatFunc.Luroth.eq_adjoin_generator (E := g.fieldRange)
  obtain ⟨w, hw⟩ := IsSubmoduleAbsExistsPred58.ge (mem_adjoin_simple_self κ _)
  refine ⟨w, w.2, fun a ha => ?_⟩
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (IsSubmoduleAbsExistsPred58.le ⟨⟨a, ha⟩, rfl⟩)
  change g w = _ at hw
  change g _ = _ at h
  rw [← hw, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_div₀] at h
  refine (mem_adjoin_simple_iff κ _).2 ⟨r, s, (congrArg L.val (g.injective h)).trans ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]; rfl
theorem lin_indep_ne_zero_lem_2 {A B : MatrixLinearNs2040 κ 2} (h : Transcendental κ (aeval x A / aeval x B)) : LinearIndependent κ ![A, B] := by
  have constantZero : aeval x B ≠ 0 := fun e => h (by rw [e, div_zero]; exact isAlgebraic_zero)
  refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' fun e => constantZero (by simp [e])).2 fun c e => h ?_)
  rw [← e, map_smul, Algebra.smul_def, mul_div_cancel_right₀ _ constantZero]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed κ] in
theorem polynomial_rings_eq_zero_of_poly_prime_lem {r s : Polynomial κ} (abelianHeightsDef_526 : r ≠ 0) (s0 : s ≠ 0) (cp : IsRelPrime r s) {e : ℕ} (he : e = max r.natDegree s.natDegree)
    (y : Fin 2 → κ) (hy : ∀ i, eval y (![r.homogenize e, s.homogenize e] i) = 0) : y = 0 := by
  have h0 : eval y (r.homogenize e) = 0 := hy 0
  have h1 : eval y (s.homogenize e) = 0 := hy 1
  by_cases core_arithmetic_le_lem_1694 : y 1 = 0
  · have k : ∀ p : Polynomial κ, eval y (p.homogenize e) = p.coeff e * y 0 ^ e := fun p => by
      rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (e, 0) (fun b hb ne => ?_) (by simp)]
      · simp [eval_monomial, Finsupp.prod_fintype]
      · have : b.2 ≠ 0 := fun z => ne (Prod.ext (by simpa [z] using hb) z)
        simp [eval_monomial, Finsupp.prod_fintype, core_arithmetic_le_lem_1694, this]
    rw [k] at h0 h1
    have : y 0 ^ e = 0 := (max_choice _ _).elim (fun q => (mul_eq_zero.1 h0).resolve_left ((he.trans q).symm ▸
      Polynomial.leadingCoeff_ne_zero.2 abelianHeightsDef_526)) fun q => (mul_eq_zero.1 h1).resolve_left
        ((he.trans q).symm ▸ Polynomial.leadingCoeff_ne_zero.2 s0)
    exact funext (Fin.forall_fin_two.2 ⟨eq_zero_of_pow_eq_zero this, core_arithmetic_le_lem_1694⟩)
  · rw [Polynomial.eval_homogenize (by omega) y core_arithmetic_le_lem_1694, mul_eq_zero, or_iff_left (pow_ne_zero _ core_arithmetic_le_lem_1694)] at h0 h1
    exact absurd (cp (Polynomial.dvd_iff_isRoot.2 h0) (Polynomial.dvd_iff_isRoot.2 h1)) (Polynomial.not_isUnit_X_sub_C _)
theorem polynomial_rings_prop_of_poly_prime_lem_4 {f : ArtinGaloisNs82 κ 2} (d2 : 2 ≤ f.d) {l : ℕ} (convexMeasureDef_642 : 0 < l) (hx : AlgebraicIndependent κ x) {A B : MatrixLinearNs2040 κ 2} (a1 : PolynomialRingsNs232 A)
    (a2 : PolynomialRingsNs232 B) (a3 : A.totalDegree = B.totalDegree) (polynomial_rings_le_lem_1128 : IsRelPrime A B) (c2 : IsRelPrime ((f.pow l).pull A) ((f.pow l).pull B))
    {w : Ω} (absDef_436 : Transcendental κ w) (polynomial_rings_exists_lem_148 : w = aeval x A / aeval x B) {r s : Polynomial κ}
    (h : aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) = Polynomial.aeval w r / Polynomial.aeval w s) : MatrixLinearNs278 f := by
  have polynomial_rings_eq_lem_4406 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have polynomial_rings_le_lem_1056 := (map_ne_zero_iff _ hx).2 a2.1
  have hA := (f.pow l).tot_deg_ne_zero_lem_4 a1
  have pb := (map_ne_zero_iff _ hx).2 ((f.pow l).tot_deg_ne_zero_lem_4 a2).1.1
  have n0 := div_ne_zero_iff.1 (h.symm.trans_ne (div_ne_zero ((map_ne_zero_iff _ hx).2 hA.1.1) pb))
  obtain ⟨r, s, c, cp, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors r (fun e => n0.1 (by simp [e])) s
  simp only [map_mul, mul_ne_zero_iff] at h n0
  rw [mul_div_mul_left _ _ n0.1.1] at h
  obtain ⟨e, he⟩ : ∃ e, e = max r.natDegree s.natDegree := ⟨_, rfl⟩
  have ev : ∀ p : Polynomial κ, p.natDegree ≤ e → aeval x (aeval ![A, B] (p.homogenize e)) = aeval x B ^ e * Polynomial.aeval w p :=
    fun p hp => by
      rw [comp_aeval_apply, ← show _ = Polynomial.aeval w p from Polynomial.aeval_homogenize_of_eq_one hp ![w, 1] rfl,
        ← matrix_linear_eq_lem_5798 (Polynomial.isHomogeneous_homogenize p)]
      exact congrArg (aeval · _) (funext fun i => by fin_cases i <;> simp [polynomial_rings_exists_lem_148, mul_div_cancel₀ _ polynomial_rings_le_lem_1056])
  have nz := polynomial_rings_eq_zero_of_poly_prime_lem (fun z => n0.1.2 (by simp [z])) (fun z => n0.2.2 (by simp [z])) cp he
  have hh : ∀ i, (![r.homogenize e, s.homogenize e] i).IsHomogeneous e :=
    Fin.forall_fin_two.2 ⟨r.isHomogeneous_homogenize, s.isHomogeneous_homogenize⟩
  obtain ⟨M, q, -, hq⟩ := mvpoly_poly_sum_exists_lem _ e hh nz
  have c1 : IsRelPrime (aeval ![A, B] (r.homogenize e)) (aeval ![A, B] (s.homogenize e)) := fun d d1 d2 => by
    have k : ∀ i, d ∣ ![A, B] i ^ (M + e) := fun i => by
      have := congrArg (aeval ![A, B]) (hq i)
      rw [Fin.sum_univ_two, map_add, map_mul, map_mul, map_pow, aeval_X] at this
      exact this ▸ dvd_add (d1.mul_left _) (d2.mul_left _)
    exact polynomial_rings_le_lem_1128.pow (k 0) (k 1)
  have id : (f.pow l).pull A * aeval ![A, B] (s.homogenize e) = aeval ![A, B] (r.homogenize e) * (f.pow l).pull B := hx (by
    rw [map_mul, map_mul, ev _ (by omega), ev _ (by omega)]
    linear_combination aeval x B ^ e * (div_eq_div_iff pb n0.2.2).1 h)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := associated_of_dvd_dvd (c1.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
    (c2.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  rw [hc, mul_comm] at core_arithmetic_eq_lem_15176
  have hB : C c * aeval ![A, B] (s.homogenize e) = (f.pow l).pull B :=
    mul_left_cancel₀ (right_ne_zero_of_mul (core_arithmetic_eq_lem_15176 ▸ hA.1.1)) (by rw [← id, ← core_arithmetic_eq_lem_15176]; ring)
  have hAB : ∀ i, (![A, B] i).IsHomogeneous A.totalDegree := Fin.forall_fin_two.2 ⟨a1.2, polynomial_rings_eq_lem_4406⟩
  have m0 : 0 < A.totalDegree := Nat.pos_of_ne_zero fun z => absDef_436 (by
    rw [polynomial_rings_exists_lem_148, totalDegree_eq_zero_iff_eq_C.1 z, totalDegree_eq_zero_iff_eq_C.1 (a3.symm.trans z), aeval_C, aeval_C, ← map_div₀]
    exact isAlgebraic_algebraMap _)
  have core_arithmetic_exists_lem_920 : f.d ^ l = e := Nat.eq_of_mul_eq_mul_left m0 (by
    rw [mul_comm, ← f.abs_eq_lem_504, ← hA.2]; exact (core_arithmetic_eq_lem_15176 ▸ ((hh 0).aeval _ hAB).C_mul c :).totalDegree hA.1.1)
  have e2 : 2 ≤ e := core_arithmetic_exists_lem_920 ▸ d2.trans (Nat.le_self_pow convexMeasureDef_642.ne' _)
  refine ⟨l, _, ![A, B], ⟨fun i => C c * ![r.homogenize e, s.homogenize e] i, e, by omega, fun i => (hh i).C_mul c,
    fun y hy => nz y fun i => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hy i))).resolve_left (by simpa using c0.ne_zero)⟩, convexMeasureDef_642, e2, hAB,
    lin_indep_ne_zero_lem_2 (polynomial_rings_exists_lem_148 ▸ absDef_436), Fin.forall_fin_two.2 ⟨core_arithmetic_eq_lem_15176.symm.trans ?_, hB.symm.trans ?_⟩⟩ <;>
    exact ((map_mul (aeval ![A, B]) _ _).trans (congrArg (· * _) (aeval_C _ c))).symm

theorem polynomial_rings_eq_lem_7232 : IsPolynomialRingsEqPred712 := fun core_arithmetic_eq_of_prime_lem_4 κ Ω _ _ _ _ _ _ f d2 l (x : Fin (2 + 1) → Ω) φ u convexMeasureDef_642 st hu => by
  have hx : AlgebraicIndependent κ x := st.lift.ind
  have hφ : ∀ A, φ (aeval x A) = aeval x ((f.pow l).pull A) := fun A => by
    rw [comp_aeval_apply, ArtinGaloisNs82.matrix_linear_eq_lem_7390]; exact congrArg (aeval · A) (funext st.lift.app)
  obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, hw⟩ := polynomial_rings_exists_lem_692 hx hu st.matrixLinearDef_916 (adjoin κ (linear_recurrence_le_lem x) ⊓ (algebraicClosure κ⟮u⟯ Ω).restrictScalars κ)
    fun a h => ⟨h.1, mem_algebraicClosure_iff.1 h.2⟩
  have absDef_436 : Transcendental κ w := fun h => st.matrixLinearDef_916 (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 h) (hw ⟨hu, (algebraicClosure κ⟮u⟯ Ω).algebraMap_mem ⟨u, mem_adjoin_simple_self κ u⟩⟩)))
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun e => absDef_436 (e ▸ isAlgebraic_zero)
  obtain ⟨A, B, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := prime_tot_deg_ne_zero_lem abelianHeightsDef_260 polynomial_rings_lt_lem_158
  have polynomial_rings_eq_lem_4406 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have e1 : φ w = aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) := by rw [polynomial_rings_exists_lem_148, map_div₀, hφ, hφ]
  have le : κ⟮u⟯ ≤ ((algebraicClosure κ⟮u⟯ Ω).restrictScalars κ).comap φ :=
    adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 st.keep)
  have m1 : φ w ∈ adjoin κ (linear_recurrence_le_lem x) := by
    rw [e1]; exact polynomial_rings_mem_lem_222 ((f.pow l).matrix_linear_eq_lem_4342 a1.2) ((f.pow l).matrix_linear_eq_lem_4342 polynomial_rings_eq_lem_4406) (hx.ne_zero 0)
  let ρ : κ⟮u⟯ →+* algebraicClosure κ⟮u⟯ Ω := (φ.toRingHom.comp (algebraMap κ⟮u⟯ Ω)).codRestrict _ fun a => le a.2
  have log_sum_prod_exists_lem : IsAlgebraic (algebraicClosure κ⟮u⟯ Ω) (φ.toRingHom w) :=
    (mem_algebraicClosure_iff.1 complexAnalyticDef_38).ringHom_of_comp_eq ρ φ.toRingHom ρ.injective (RingHom.ext fun _ => rfl)
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (hw ⟨m1, mem_algebraicClosure_iff.2 (log_sum_prod_exists_lem.restrictScalars κ⟮u⟯)⟩)
  exact polynomial_rings_prop_of_poly_prime_lem_4 d2 convexMeasureDef_642 hx a1 a2 a3 polynomial_rings_le_lem_1128 ((core_arithmetic_eq_of_prime_lem_4.1 κ 2 (f.pow l)).2 A B polynomial_rings_le_lem_1128) absDef_436 polynomial_rings_exists_lem_148 (e1.symm.trans h)

end ArtinGaloisNs2890.PolynomialRingsNs1370
