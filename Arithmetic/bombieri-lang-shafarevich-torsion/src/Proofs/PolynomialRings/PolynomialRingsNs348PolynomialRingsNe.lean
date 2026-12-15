import Proofs.MatrixLinear.PolynomialRingsNs348MatrixLinearMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs348
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem polynomial_rings_ne_zero_of_card_lem (S : Finset ArtinGaloisStruct462) : ∃ T : Finset PolynomialRingsNs244, T.card ≤ S.card + 1 ∧
    ∀ a : PolynomialRingsNs244, (a.rep 0 ≠ 0 → a.rep 1 / a.rep 0 ∈ S) → a ∈ T := by
  classical
  refine ⟨insert (.mk ArtinGaloisStruct462 ![0, 1] fun e => one_ne_zero (congrFun e 1))
    (S.image fun P => .mk ArtinGaloisStruct462 ![1, P] fun e => one_ne_zero (congrFun e 0)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le), fun a h => Finset.mem_insert.2 ?_⟩
  by_cases z : a.rep 0 = 0
  · refine .inl (a.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 1, ?_⟩))
    funext i
    fin_cases i <;> simp [z]
  · exact .inr (Finset.mem_image.2 ⟨_, h z, (a.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 0, (artin_galois_eq_lem_7100 z).symm⟩)).symm⟩)

theorem polynomial_rings_dvd_of_prime_lem_6 {p : Polynomial ArtinGaloisStruct462} {P : ArtinGaloisStruct462} (h : p.eval P = 0) (h' : p.derivative.eval P = 0) :
    (Polynomial.X - Polynomial.C P) ^ 2 ∣ p := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h
  rw [sq]
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 (by simpa using h'))

def mvpolyPolyDef_42 {k : Type} [Field k] (i : Fin 2) (α : k) : MatrixLinearNs2040 k 2 := X i.succ - C α * X 0

theorem deriv_lt_lem_18 {k : Type} [Field k] (i j : Fin 2) (α : k) : pderiv j.succ (mvpolyPolyDef_42 i α) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [mvpolyPolyDef_42, h, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem deriv_prime_exists_lem {k : Type} [Field k] (i : Fin 2) (α : k) : PolynomialRingsNs232 (mvpolyPolyDef_42 i α) :=
  (PolynomialRingsNs232.tot_deg_eq_lem_24 ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) fun e => one_ne_zero
    (((deriv_lt_lem_18 i i α).trans (if_pos rfl)).symm.trans ((congrArg (pderiv i.succ) e).trans (map_zero _)))).1

theorem polynomial_rings_exists_of_prime_lem_8 {k : Type} [Field k] {A B : MatrixLinearNs2040 k 2} (hA : PolynomialRingsNs232 A) (hB : PolynomialRingsNs232 B) (h : IsRelPrime A B) (i : Fin 2) :
    ∃ R : Finset k, ∀ y : Fin 3 → k, y 0 ≠ 0 → eval y A = 0 → eval y B = 0 → ∃ α ∈ R, eval y (mvpolyPolyDef_42 i α) = 0 := by
  classical
  obtain ⟨ρ, U, V, h0, e⟩ := elim hA hB h 0 i.succ (Fin.succ_ne_zero i).symm
  refine ⟨ρ.roots.toFinset, fun y sumDef_200 a b => ⟨(y 0)⁻¹ * y i.succ, Multiset.mem_toFinset.2
    ((Polynomial.mem_roots h0).2 ?_), by simp [mvpolyPolyDef_42, mul_right_comm _ _ (y 0), sumDef_200]⟩⟩
  have := e k ((y 0)⁻¹ • y) (inv_mul_cancel₀ sumDef_200)
  rw [matrix_linear_eq_lem_5798 hA.2, matrix_linear_eq_lem_5798 hB.2, show aeval y A = 0 from a, show aeval y B = 0 from b] at this
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem polynomial_rings_exists_of_prime_lem {A B : MatrixLinearNs2040 Q 2} (hA : PolynomialRingsNs232 A) (hB : PolynomialRingsNs232 B) (h : IsRelPrime A B) (i : Fin 2) : ∃ R : Finset Q,
    ∀ᶠ n in convexMeasureDef_686, ∀ p : Fin 3 → ArtinGaloisStruct462, p 0 ≠ 0 → eval p (val_mem_lem n A) = 0 → eval p (val_mem_lem n B) = 0 →
      ∃ α ∈ R, eval p (val_mem_lem n (mvpolyPolyDef_42 i α)) = 0 := by
  obtain ⟨R, hR⟩ := polynomial_rings_exists_of_prime_lem_8 hA hB h i
  refine ⟨R, polynomial_rings_eventually_lem_46 fun y => ?_⟩
  by_cases h0 : y 0 = 0
  · exact (polynomial_rings_iff_lem_116.1 h0).mono fun n e c => absurd e c
  by_cases h1 : eval y A = 0
  swap
  · exact (polynomial_rings_eventually_lem_54 (mt artin_galois_eq_zero_of_mvpoly_poly_lem_94.2 h1)).mono fun n e _ c => absurd c e
  by_cases h2 : eval y B = 0
  swap
  · exact (polynomial_rings_eventually_lem_54 (mt artin_galois_eq_zero_of_mvpoly_poly_lem_94.2 h2)).mono fun n e _ _ c => absurd c e
  obtain ⟨α, a, e⟩ := hR y h0 h1 h2
  exact (artin_galois_eq_zero_of_mvpoly_poly_lem_94.1 e).mono fun n e _ _ _ => ⟨α, a, e⟩

theorem matrixDef_20 {k : Type} [Field k] [CharZero k] {A : MatrixLinearNs2040 k 2} (h : Squarefree A) :
    ∃ l : k, IsRelPrime A (pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)) := by
  have fin : ∀ π ∈ {π | π ∈ UniqueFactorizationMonoid.factors A},
      {l : k | π ∣ pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)}.Finite := fun π hπ => by
    have p := UniqueFactorizationMonoid.prime_of_factor π hπ
    obtain ⟨c, hc⟩ := PolynomialRingsNs.deriv_exists_of_mvpoly_poly_lem p h (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    haveI := (Ideal.span_singleton_prime p.ne_zero).2 p
    have z : ∀ x, Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x := fun x =>
      Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
    generalize Ideal.Quotient.mk (Ideal.span {π}) = ψ at z
    refine ((Polynomial.finite_setOf_isRoot (p := Polynomial.C (ψ (pderiv 0 A)) + (Polynomial.X *
      Polynomial.C (ψ (pderiv 1 A)) + Polynomial.X ^ 2 * Polynomial.C (ψ (pderiv 2 A)))) fun e => hc ((z _).1 ?_)).preimage
      (ψ.comp C).injective.injOn).subset fun l hl => ?_
    · have := congrArg (Polynomial.coeff · c) e
      fin_cases c <;> simpa [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] using this
    · have := (z _).2 hl
      simp only [map_add, map_mul, map_pow] at this
      simpa only [Set.mem_preimage, Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RingHom.comp_apply] using this
  obtain ⟨l, hl⟩ := ((Multiset.finite_toSet _).biUnion fin).exists_notMem
  refine ⟨l, (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.ne_zero).2 fun d h1 h2 p => ?_⟩
  obtain ⟨π, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h.ne_zero p.irreducible h1
  exact hl (Set.mem_biUnion a (b.symm.dvd.trans h2))

theorem coreArithmeticDef_1870 {A : MatrixLinearNs2040 Q 2} (hA : PolynomialRingsNs232 A) (h : Squarefree A) : ∃ B, PolynomialRingsNs232 B ∧ IsRelPrime A B ∧ ∀ᶠ n in convexMeasureDef_686,
    ∀ p : Fin 3 → ArtinGaloisStruct462, eval p (val_mem_lem n A) = 0 → (∀ i, eval p (pderiv i (val_mem_lem n A)) = 0) → eval p (val_mem_lem n B) = 0 := by
  by_cases u : IsUnit A
  · exact ⟨A, hA, u.isRelPrime_left, .of_forall fun _ _ e _ => e⟩
  obtain ⟨l, hl⟩ := matrixDef_20 h
  refine ⟨_, (PolynomialRingsNs232.tot_deg_eq_lem_24 (hA.2.pderiv.add ((hA.2.pderiv.C_mul _).add (hA.2.pderiv.C_mul _)))
    fun e => u (isRelPrime_zero_right.1 (e ▸ hl))).1, hl, ?_⟩
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_14 (pderiv 0 A) (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A),
    polynomial_rings_eventually_of_mvpoly_poly_lem_14 (C l * pderiv 1 A) (C (l ^ 2) * pderiv 2 A), polynomial_rings_eventually_of_mvpoly_poly_lem_10 (C l) (pderiv 1 A), polynomial_rings_eventually_of_mvpoly_poly_lem_10 (C (l ^ 2)) (pderiv 2 A),
    eventually_all.2 fun i => deriv_eventually_of_mvpoly_poly_lem i A] with n h1 h2 h3 h4 h5 p _ e
  rw [h1, h2, h3, h4, h5, h5, h5, map_add, map_add, map_mul, map_mul, e, e, e, mul_zero, mul_zero, add_zero, add_zero]

theorem both {m : ℕ → ℕ} {ι : ℕ → Fin 3 → MatrixLinearNs2040 ArtinGaloisStruct462 1} (co : Core m ι)
    (hm : Tendsto m convexMeasureDef_686 atTop) {A B : MatrixLinearNs2040 Q 2} (hA : PolynomialRingsNs232 A) (hB : PolynomialRingsNs232 B)
    (h : IsRelPrime A B) : ∀ᶠ n in convexMeasureDef_686, ∃ T : Finset PolynomialRingsNs244, T.card ≤ 8 * m n ∧ ∀ a : PolynomialRingsNs244, (∀ P p, a.rep 0 ≠ 0 →
      P = a.rep 1 / a.rep 0 → (p = fun i => (polynomialRingsDef_188 (ι n i)).eval P) → p 0 ≠ 0 →
        eval p (val_mem_lem n A) = 0 ∧ eval p (val_mem_lem n B) = 0 ∨ (∃ i : Fin 2, eval p (pderiv i.succ (val_mem_lem n A)) ≠ 0) ∧
          (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => polynomialRingsDef_188 (ι n i)) (val_mem_lem n A)) → a ∈ T := by
  obtain ⟨R, hR⟩ := polynomial_rings_exists_of_prime_lem hA hB h 0
  obtain ⟨R', hR'⟩ := polynomial_rings_exists_of_prime_lem hA hB h 1
  let f : R × R' ⊕ Fin 2 → Fin 2 → MatrixLinearNs2040 Q 2 := Sum.elim (fun b => ![mvpolyPolyDef_42 0 b.1, mvpolyPolyDef_42 1 b.2]) ![![A, mvpolyPolyDef_42 1 0], ![mvpolyPolyDef_42 0 0, A]]
  have d := fun i j α => deriv_lt_lem_18 (k := Q) i j α
  have d0 : ∀ i α, pderiv 1 (mvpolyPolyDef_42 i α) = _ := fun i α => d i 0 α
  have d1 : ∀ i α, pderiv 2 (mvpolyPolyDef_42 i α) = _ := fun i α => d i 1 α
  have mvpolyPolyDef_950 : ∀ b, IsDerivExistsPred14 (f (.inl b)) = C 1 := fun b => by simp [f, IsDerivExistsPred14, d0, d1]
  have core_arithmetic_eq_lem_9840 : ∀ i : Fin 2, IsDerivExistsPred14 (f (.inr i)) = pderiv i.succ A := fun i => by fin_cases i <;> simp [f, IsDerivExistsPred14, d0, d1]
  filter_upwards [co _ f (by
      rintro (b | b) i
      · fin_cases i <;> exact deriv_prime_exists_lem _ _
      · fin_cases b <;> fin_cases i
        exacts [hA, deriv_prime_exists_lem _ _, deriv_prime_exists_lem _ _, hA]),
    hR, hR', eventually_all.2 fun b => polynomial_rings_eventually_of_mvpoly_poly_lem_10 (f b 0) (f b 1), eventually_all.2 fun i => deriv_eventually_of_mvpoly_poly_lem i A,
    mvpoly_poly_eventually_lem_36 (τ := Fin 3) (1 : Q), polynomial_rings_eventually_lem_28 (one_ne_zero : (1 : Q) ≠ 0), hm.eventually_ge_atTop 1]
    with n ⟨S, s1, s2⟩ r1 r2 c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 m1
  obtain ⟨T, t1, t2⟩ := polynomial_rings_ne_zero_of_card_lem S
  refine ⟨T, by omega, fun a ha => t2 a fun a0 => s2 _ fun p0 => ?_⟩
  rcases ha _ _ a0 rfl rfl p0 with ⟨h1, h2⟩ | ⟨⟨i, h1⟩, h2⟩
  · obtain ⟨α, a1, a2⟩ := r1 _ p0 h1 h2
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := r2 _ p0 h1 h2
    refine ⟨.inl (⟨α, a1⟩, ⟨β, mvpoly_poly_eq_lem_1986⟩), by rw [mvpolyPolyDef_950, matrix_linear_eq_lem_12938, eval_C]; exact combinatoricsGraphDef_634, ?_⟩
    rw [c1, map_mul, sq]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 ((polynomial_rings_eq_of_mvpoly_poly_lem_650 _ _ _).trans a2))
      (Polynomial.dvd_iff_isRoot.2 ((polynomial_rings_eq_of_mvpoly_poly_lem_650 _ _ _).trans polynomial_rings_eq_lem_4406))
  · refine ⟨.inr i, by rw [core_arithmetic_eq_lem_9840, c2]; exact h1, ?_⟩
    rw [c1, map_mul]
    fin_cases i
    exacts [h2.mul_right _, h2.mul_left _]

theorem polynomial_rings_eq_of_tendsto_lem (co : ∀ m ι (q : ℕ → MatrixLinearNs2040 ArtinGaloisStruct462 2), (∀ n, CoreArithmeticInjNs2 (m n) (ι n) (q n)) → Tendsto m convexMeasureDef_686 atTop → Core m ι) : IsTendstoPrimeCardEventuallyPred := by
  refine fun _ => ⟨8, fun m ι q hp hm A hA _ => ⟨fun B hB _ h => (both (co m ι q hp hm) hm hA hB h).mono
    fun n ⟨T, t1, t2⟩ => ⟨T, t1, fun a h1 h2 => t2 a fun P p a0 e1 e2 _ => .inl ?_⟩, fun h => ?_⟩⟩
  · rw [show IsConvexMeasureExistsPred2 (ι n) a.rep = a.rep 0 ^ m n • p from _root_.funext fun i => by
      rw [e2, e1]; exact matrix_linear_eq_lem_6660 ((hp n).hom.1 i) a0] at h1 h2
    rw [matrix_linear_eq_lem_136 (mvpoly_poly_supp_eventually_lem_16 hA.2 n)] at h1
    rw [matrix_linear_eq_lem_136 (mvpoly_poly_supp_eventually_lem_16 hB.2 n)] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0)),
      (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0))⟩
  obtain ⟨B, hB, c, e⟩ := coreArithmeticDef_1870 hA h
  filter_upwards [both (co m ι q hp hm) hm hA hB c, e] with n ⟨T, t1, t2⟩ e
  refine ⟨T, t1, fun a ⟨h1, h2⟩ => t2 a fun P p a0 e1 e2 p0 => ?_⟩
  have hh := mvpoly_poly_supp_eventually_lem_16 hA.2 n
  have hG : (bind₁ (ι n) (val_mem_lem n A)).IsHomogeneous _ := hh.aeval _ (hp n).hom.1
  have h_le_hyp_10430 : polynomialRingsDef_188 (bind₁ (ι n) (val_mem_lem n A)) = aeval (fun i => polynomialRingsDef_188 (ι n i)) (val_mem_lem n A) :=
    DFunLike.congr_fun (comp_aeval (ι n) polynomialRingsDef_188) _
  have linear_recurrence_eq_lem_486 := (mul_eq_zero.1 ((matrix_linear_eq_lem_6660 hG a0).symm.trans h1)).resolve_left (pow_ne_zero _ a0)
  have linear_recurrence_eq_lem_500 := (mul_eq_zero.1 ((matrix_linear_eq_lem_6660 hG.pderiv a0).symm.trans (h2 1))).resolve_left (pow_ne_zero _ a0)
  rw [← mvpoly_poly_deriv_ne_zero_lem] at linear_recurrence_eq_lem_500
  rw [h_le_hyp_10430, ← e1] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine or_iff_not_imp_right.2 fun c => ?_
  have linear_recurrence_eq_lem_320 : ∀ i : Fin 2, eval p (pderiv i.succ (val_mem_lem n A)) = 0 := fun i => by_contra fun h => c ⟨⟨i, h⟩, polynomial_rings_dvd_of_prime_lem_6 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500⟩
  have linear_recurrence_eq_lem_844 : eval p (val_mem_lem n A) = 0 := e2 ▸ (polynomial_rings_eq_of_mvpoly_poly_lem_650 _ _ _).symm.trans linear_recurrence_eq_lem_486
  refine ⟨linear_recurrence_eq_lem_844, e p linear_recurrence_eq_lem_844 (Fin.cases ?_ linear_recurrence_eq_lem_320)⟩
  have := congrArg (eval p) hh.sum_X_mul_pderiv
  rw [map_nsmul, linear_recurrence_eq_lem_844, nsmul_zero, map_sum, Fin.sum_univ_succ] at this
  simp only [map_mul, eval_X, linear_recurrence_eq_lem_320, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p0

end
end ArtinGaloisNs2890.PolynomialRingsNs348
