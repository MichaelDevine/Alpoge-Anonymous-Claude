import Proofs.Derivation.DerivationMvpolyPolyEq15
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_1358
open MvPolynomial aux_sym_10583 AuxNs aux_sym_10004.AuxNs3998
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem aux_decl_32 (S : Finset aux_sym_7787) : ∃ T : Finset aux_sym_918, T.card ≤ S.card + 1 ∧
    ∀ a : aux_sym_918, (a.rep 0 ≠ 0 → a.rep 1 / a.rep 0 ∈ S) → a ∈ T := by
  classical
  refine ⟨insert (.mk aux_sym_7787 ![0, 1] fun e => one_ne_zero (congrFun e 1))
    (S.image fun P => .mk aux_sym_7787 ![1, P] fun e => one_ne_zero (congrFun e 0)),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le), fun a h => Finset.mem_insert.2 ?_⟩
  by_cases z : a.rep 0 = 0
  · refine .inl (a.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 1, ?_⟩))
    funext i
    fin_cases i <;> simp [z]
  · exact .inr (Finset.mem_image.2 ⟨_, h z, (a.mk_rep.symm.trans
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨a.rep 0, (aux_sym_7565 z).symm⟩)).symm⟩)

theorem aux_lem_32310 {p : Polynomial aux_sym_7787} {P : aux_sym_7787} (h : p.eval P = 0) (h' : p.derivative.eval P = 0) :
    (Polynomial.X - Polynomial.C P) ^ 2 ∣ p := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 h
  rw [sq]
  exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 (by simpa using h'))

def aux_decl_292 {k : Type} [Field k] (i : Fin 2) (α : k) : aux_sym_7951 k 2 := X i.succ - C α * X 0

theorem mvpoly_eq_lem_234 {k : Type} [Field k] (i j : Fin 2) (α : k) : pderiv j.succ (aux_decl_292 i α) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [aux_decl_292, h, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem aux_lem_28686 {k : Type} [Field k] (i : Fin 2) (α : k) : AuxNs781 (aux_decl_292 i α) :=
  (AuxNs781.mvpoly_eq_lem_164 ((isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)) fun e => one_ne_zero
    (((mvpoly_eq_lem_234 i i α).trans (if_pos rfl)).symm.trans ((congrArg (pderiv i.succ) e).trans (map_zero _)))).1

theorem aux_lem_18671 {k : Type} [Field k] {A B : aux_sym_7951 k 2} (hA : AuxNs781 A) (hB : AuxNs781 B) (h : IsRelPrime A B) (i : Fin 2) :
    ∃ R : Finset k, ∀ y : Fin 3 → k, y 0 ≠ 0 → eval y A = 0 → eval y B = 0 → ∃ α ∈ R, eval y (aux_decl_292 i α) = 0 := by
  classical
  obtain ⟨ρ, U, V, h0, e⟩ := elim hA hB h 0 i.succ (Fin.succ_ne_zero i).symm
  refine ⟨ρ.roots.toFinset, fun y aux_sym_3129 a b => ⟨(y 0)⁻¹ * y i.succ, Multiset.mem_toFinset.2
    ((Polynomial.mem_roots h0).2 ?_), by simp [aux_decl_292, mul_right_comm _ _ (y 0), aux_sym_3129]⟩⟩
  have := e k ((y 0)⁻¹ • y) (inv_mul_cancel₀ aux_sym_3129)
  rw [aeval_eq_lem_68 hA.2, aeval_eq_lem_68 hB.2, show aeval y A = 0 from a, show aeval y B = 0 from b] at this
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem aux_sym_51 {A B : aux_sym_7951 Q 2} (hA : AuxNs781 A) (hB : AuxNs781 B) (h : IsRelPrime A B) (i : Fin 2) : ∃ R : Finset Q,
    ∀ᶠ n in auxDef_11078, ∀ p : Fin 3 → aux_sym_7787, p 0 ≠ 0 → eval p (aux_sym_158 n A) = 0 → eval p (aux_sym_158 n B) = 0 →
      ∃ α ∈ R, eval p (aux_sym_158 n (aux_decl_292 i α)) = 0 := by
  obtain ⟨R, hR⟩ := aux_lem_18671 hA hB h i
  refine ⟨R, eventually_lem_14 fun y => ?_⟩
  by_cases h0 : y 0 = 0
  · exact (eventually_iff_lem_7.1 h0).mono fun n e c => absurd e c
  by_cases h1 : eval y A = 0
  swap
  · exact (eventually_lem_17 (mt aux_sym_8031.2 h1)).mono fun n e _ c => absurd c e
  by_cases h2 : eval y B = 0
  swap
  · exact (eventually_lem_17 (mt aux_sym_8031.2 h2)).mono fun n e _ _ c => absurd c e
  obtain ⟨α, a, e⟩ := hR y h0 h1 h2
  exact (aux_sym_8031.1 e).mono fun n e _ _ _ => ⟨α, a, e⟩

theorem aux_sym_382 {k : Type} [Field k] [CharZero k] {A : aux_sym_7951 k 2} (h : Squarefree A) :
    ∃ l : k, IsRelPrime A (pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)) := by
  have fin : ∀ π ∈ {π | π ∈ UniqueFactorizationMonoid.factors A},
      {l : k | π ∣ pderiv 0 A + (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A)}.Finite := fun π hπ => by
    have p := UniqueFactorizationMonoid.prime_of_factor π hπ
    obtain ⟨c, hc⟩ := AuxNs.mvpoly_lem_4 p h (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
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

theorem aux_decl_796 {A : aux_sym_7951 Q 2} (hA : AuxNs781 A) (h : Squarefree A) : ∃ B, AuxNs781 B ∧ IsRelPrime A B ∧ ∀ᶠ n in auxDef_11078,
    ∀ p : Fin 3 → aux_sym_7787, eval p (aux_sym_158 n A) = 0 → (∀ i, eval p (pderiv i (aux_sym_158 n A)) = 0) → eval p (aux_sym_158 n B) = 0 := by
  by_cases u : IsUnit A
  · exact ⟨A, hA, u.isRelPrime_left, .of_forall fun _ _ e _ => e⟩
  obtain ⟨l, hl⟩ := aux_sym_382 h
  refine ⟨_, (AuxNs781.mvpoly_eq_lem_164 (hA.2.pderiv.add ((hA.2.pderiv.C_mul _).add (hA.2.pderiv.C_mul _)))
    fun e => u (isRelPrime_zero_right.1 (e ▸ hl))).1, hl, ?_⟩
  filter_upwards [aux_lem_12587 (pderiv 0 A) (C l * pderiv 1 A + C (l ^ 2) * pderiv 2 A),
    aux_lem_12587 (C l * pderiv 1 A) (C (l ^ 2) * pderiv 2 A), eventually_eq_of_mvpoly_lem (C l) (pderiv 1 A), eventually_eq_of_mvpoly_lem (C (l ^ 2)) (pderiv 2 A),
    eventually_all.2 fun i => mvpoly_eventually_eq_lem i A] with n h1 h2 h3 h4 h5 p _ e
  rw [h1, h2, h3, h4, h5, h5, h5, map_add, map_add, map_mul, map_mul, e, e, e, mul_zero, mul_zero, add_zero, add_zero]

theorem both {m : ℕ → ℕ} {ι : ℕ → Fin 3 → aux_sym_7951 aux_sym_7787 1} (co : Core m ι)
    (hm : Tendsto m auxDef_11078 atTop) {A B : aux_sym_7951 Q 2} (hA : AuxNs781 A) (hB : AuxNs781 B)
    (h : IsRelPrime A B) : ∀ᶠ n in auxDef_11078, ∃ T : Finset aux_sym_918, T.card ≤ 8 * m n ∧ ∀ a : aux_sym_918, (∀ P p, a.rep 0 ≠ 0 →
      P = a.rep 1 / a.rep 0 → (p = fun i => (aux_sym_1602 (ι n i)).eval P) → p 0 ≠ 0 →
        eval p (aux_sym_158 n A) = 0 ∧ eval p (aux_sym_158 n B) = 0 ∨ (∃ i : Fin 2, eval p (pderiv i.succ (aux_sym_158 n A)) ≠ 0) ∧
          (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => aux_sym_1602 (ι n i)) (aux_sym_158 n A)) → a ∈ T := by
  obtain ⟨R, hR⟩ := aux_sym_51 hA hB h 0
  obtain ⟨R', hR'⟩ := aux_sym_51 hA hB h 1
  let f : R × R' ⊕ Fin 2 → Fin 2 → aux_sym_7951 Q 2 := Sum.elim (fun b => ![aux_decl_292 0 b.1, aux_decl_292 1 b.2]) ![![A, aux_decl_292 1 0], ![aux_decl_292 0 0, A]]
  have d := fun i j α => mvpoly_eq_lem_234 (k := Q) i j α
  have d0 : ∀ i α, pderiv 1 (aux_decl_292 i α) = _ := fun i α => d i 0 α
  have d1 : ∀ i α, pderiv 2 (aux_decl_292 i α) = _ := fun i α => d i 1 α
  have aux_sym_7167 : ∀ b, aux_sym_7980 (f (.inl b)) = C 1 := fun b => by simp [f, aux_sym_7980, d0, d1]
  have aux_sym_4350 : ∀ i : Fin 2, aux_sym_7980 (f (.inr i)) = pderiv i.succ A := fun i => by fin_cases i <;> simp [f, aux_sym_7980, d0, d1]
  filter_upwards [co _ f (by
      rintro (b | b) i
      · fin_cases i <;> exact aux_lem_28686 _ _
      · fin_cases b <;> fin_cases i
        exacts [hA, aux_lem_28686 _ _, aux_lem_28686 _ _, hA]),
    hR, hR', eventually_all.2 fun b => eventually_eq_of_mvpoly_lem (f b 0) (f b 1), eventually_all.2 fun i => mvpoly_eventually_eq_lem i A,
    mvpoly_eventually_eq_lem_3 (τ := Fin 3) (1 : Q), eventually_ne_zero_lem_8 (one_ne_zero : (1 : Q) ≠ 0), hm.eventually_ge_atTop 1]
    with n ⟨S, s1, s2⟩ r1 r2 c1 c2 aux_sym_10146 aux_sym_10046 m1
  obtain ⟨T, t1, t2⟩ := aux_decl_32 S
  refine ⟨T, by omega, fun a ha => t2 a fun a0 => s2 _ fun p0 => ?_⟩
  rcases ha _ _ a0 rfl rfl p0 with ⟨h1, h2⟩ | ⟨⟨i, h1⟩, h2⟩
  · obtain ⟨α, a1, a2⟩ := r1 _ p0 h1 h2
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := r2 _ p0 h1 h2
    refine ⟨.inl (⟨α, a1⟩, ⟨β, aux_sym_8407⟩), by rw [aux_sym_7167, aux_sym_10146, eval_C]; exact aux_sym_10046, ?_⟩
    rw [c1, map_mul, sq]
    exact mul_dvd_mul (Polynomial.dvd_iff_isRoot.2 ((aeval_eval_eq_of_mvpoly_lem_36 _ _ _).trans a2))
      (Polynomial.dvd_iff_isRoot.2 ((aeval_eval_eq_of_mvpoly_lem_36 _ _ _).trans aux_sym_6691))
  · refine ⟨.inr i, by rw [aux_sym_4350, c2]; exact h1, ?_⟩
    rw [c1, map_mul]
    fin_cases i
    exacts [h2.mul_right _, h2.mul_left _]

theorem of_tendsto_filter_lem_12 (co : ∀ m ι (q : ℕ → aux_sym_7951 aux_sym_7787 2), (∀ n, aux_sym_7730 (m n) (ι n) (q n)) → Tendsto m auxDef_11078 atTop → Core m ι) : subfieldTendstoEventuallyDef := by
  refine fun _ => ⟨8, fun m ι q hp hm A hA _ => ⟨fun B hB _ h => (both (co m ι q hp hm) hm hA hB h).mono
    fun n ⟨T, t1, t2⟩ => ⟨T, t1, fun a h1 h2 => t2 a fun P p a0 e1 e2 _ => .inl ?_⟩, fun h => ?_⟩⟩
  · rw [show aux_sym_283 (ι n) a.rep = a.rep 0 ^ m n • p from _root_.funext fun i => by
      rw [e2, e1]; exact eval_eq_lem_68 ((hp n).hom.1 i) a0] at h1 h2
    rw [eval_lem (aux_lem_33040 hA.2 n)] at h1
    rw [eval_lem (aux_lem_33040 hB.2 n)] at h2
    exact ⟨(mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0)),
      (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (pow_ne_zero _ a0))⟩
  obtain ⟨B, hB, c, e⟩ := aux_decl_796 hA h
  filter_upwards [both (co m ι q hp hm) hm hA hB c, e] with n ⟨T, t1, t2⟩ e
  refine ⟨T, t1, fun a ⟨h1, h2⟩ => t2 a fun P p a0 e1 e2 p0 => ?_⟩
  have hh := aux_lem_33040 hA.2 n
  have hG : (bind₁ (ι n) (aux_sym_158 n A)).IsHomogeneous _ := hh.aeval _ (hp n).hom.1
  have h_step_37178 : aux_sym_1602 (bind₁ (ι n) (aux_sym_158 n A)) = aeval (fun i => aux_sym_1602 (ι n i)) (aux_sym_158 n A) :=
    DFunLike.congr_fun (comp_aeval (ι n) aux_sym_1602) _
  have aux_sym_5336 := (mul_eq_zero.1 ((eval_eq_lem_68 hG a0).symm.trans h1)).resolve_left (pow_ne_zero _ a0)
  have aux_sym_5555 := (mul_eq_zero.1 ((eval_eq_lem_68 hG.pderiv a0).symm.trans (h2 1))).resolve_left (pow_ne_zero _ a0)
  rw [← mvpoly_eq_lem_11] at aux_sym_5555
  rw [h_step_37178, ← e1] at aux_sym_5336 aux_sym_5555
  refine or_iff_not_imp_right.2 fun c => ?_
  have aux_sym_3657 : ∀ i : Fin 2, eval p (pderiv i.succ (aux_sym_158 n A)) = 0 := fun i => by_contra fun h => c ⟨⟨i, h⟩, aux_lem_32310 aux_sym_5336 aux_sym_5555⟩
  have aux_sym_9236 : eval p (aux_sym_158 n A) = 0 := e2 ▸ (aeval_eval_eq_of_mvpoly_lem_36 _ _ _).symm.trans aux_sym_5336
  refine ⟨aux_sym_9236, e p aux_sym_9236 (Fin.cases ?_ aux_sym_3657)⟩
  have := congrArg (eval p) hh.sum_X_mul_pderiv
  rw [map_nsmul, aux_sym_9236, nsmul_zero, map_sum, Fin.sum_univ_succ] at this
  simp only [map_mul, eval_X, aux_sym_3657, mul_zero, Finset.sum_const_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left p0

end
end aux_sym_10004.aux_sym_1358
