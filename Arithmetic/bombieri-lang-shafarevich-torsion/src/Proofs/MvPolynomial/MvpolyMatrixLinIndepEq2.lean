import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial AuxNs
variable {κ : Type} [Field κ]

theorem aux_eq_lem_874 (f : aux_sym_328 κ 2) (m n : ℕ) (A : aux_sym_7951 κ 2) : (f.pow (m + n)).pull A = (f.pow m).pull ((f.pow n).pull A) := by
  rw [aux_sym_328.aux_eq_lem_181, aux_sym_328.aux_eq_lem_10283]
theorem exists_of_prime_lem_6 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q A : R} (aux_sym_2105 : A ≠ 0)
    (h : ∀ p, Prime p → p ∣ A → Associated p q) : ∃ k, Associated A (q ^ k) := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl aux_sym_2105
  | h₂ u hu => exact ⟨0, by rwa [pow_zero, associated_one_iff_isUnit]⟩
  | h₃ a p a0 hp ih =>
    obtain ⟨k, hk⟩ := ih a0 fun p' b c => h p' b (c.mul_left _)
    exact ⟨k + 1, pow_succ' q k ▸ (h p hp (dvd_mul_right _ _)).mul_mul hk⟩
theorem mvpoly_lt_of_prime_lem {E : aux_sym_7951 κ 2} (h : Prime E) : 0 < E.totalDegree := Nat.pos_of_ne_zero fun z => by
  rw [totalDegree_eq_zero_iff_eq_C] at z
  exact h.not_isUnit (z ▸ (Ne.isUnit fun e => h.ne_zero (z.trans (by simp [e]))).map C)
theorem aux_lem_17798 {f : aux_sym_328 κ 2} {q : aux_sym_7951 κ 2} {l : ℕ} (h : q ∣ (f.pow l).pull q) (n : ℕ) : q ∣ (f.pow (l * n)).pull q := by
  induction n with
  | zero => rw [mul_zero, aux_sym_328.aux_eq_lem_5227, aux_sym_328.aux_sym_3247]
  | succ n ih => rw [Nat.mul_succ, aux_eq_lem_874]; exact ih.trans (map_dvd _ h)
variable [IsAlgClosed κ]
theorem ne_zero_of_prime_lem_4 (g : aux_sym_328 κ 2) {E : aux_sym_7951 κ 2} (hE : Prime E) (aux_sym_9634 : AuxNs781 E) (h : ∀ p, Prime p → p ∣ g.pull E → Associated p E) :
    ∃ c, c ≠ 0 ∧ g.pull E = C c * E ^ g.d := by
  have F := g.mvpoly_eq_lem_14 aux_sym_9634
  obtain ⟨k, u, hu⟩ := (exists_of_prime_lem_6 F.1.1 h).imp fun _ => Associated.symm
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [hc, mul_comm] at hu
  have := (hu ▸ (aux_sym_9634.2.pow k).C_mul c :).totalDegree F.1.1
  rw [F.2, mul_comm] at this
  exact ⟨c, c0.ne_zero, by rw [← hu, Nat.eq_of_mul_eq_mul_left (mvpoly_lt_of_prime_lem hE) this]⟩

theorem of_prime_lem_26 (aux_sym_1175 : algHomPrimeDef_11) (one : AuxNs76 fun _ _ f => ∀ q c k, Prime q → AuxNs781 q → f.pull q = C c * q ^ f.d →
    ¬ Associated f.aux_sym_211 (q ^ k)) : auxDef_5665 := fun κ _ _ _ f d2 hj => or_iff_not_imp_left.2 fun nm => by
  classical
  obtain ⟨G, aux_sym_4746, hG⟩ : ∃ G : aux_sym_7951 κ 2, G ≠ 0 ∧ ∀ E, Prime E → AuxNs3358 f E → E ∣ G := by
    by_contra! c
    exact nm c
  have up : ∀ E l p, Prime E → AuxNs3358 f E → p ∣ (f.pow l).pull E → AuxNs3358 f p := fun E l p a b c => by
    obtain ⟨q, m, h1, h2⟩ := b.2 E a dvd_rfl
    exact ⟨((f.pow l).mvpoly_eq_lem_14 b.1).1.aux_sym_339 c, fun E' _ d => ⟨q, l + m, h1, by
      rw [aux_eq_lem_874]; exact (d.trans c).trans (map_dvd _ h2)⟩⟩
  have cp : ∀ l (p A E : aux_sym_7951 κ 2), Prime p → Prime E → p ∣ (f.pow l).pull E → p ∣ (f.pow l).pull A → E ∣ A := fun l p A E a b c d =>
    by_contra fun n => a.not_isUnit ((aux_sym_1175.1 κ 2 _).2 _ _ (b.irreducible.isRelPrime_iff_not_dvd.2 n) c d)
  have ex : ∀ A : aux_sym_7951 κ 2, A ≠ 0 → 0 < A.totalDegree → ∃ p, Prime p ∧ p ∣ A := fun A a b =>
    (WfDvdMonoid.exists_irreducible_factor (fun u => b.ne' (isUnit_iff_totalDegree_of_isReduced.1 u).2) a).imp
      fun _ h => ⟨h.1.prime, h.2⟩
  have aux_sym_5201 : ∀ E, Prime E → AuxNs3358 f E → ∃ l, 0 < l ∧ E ∣ (f.pow l).pull E := fun E a b => by
    choose p p1 p2 using fun n => ex _ ((f.pow n).mvpoly_eq_lem_14 b.1).1.1 
      ((mul_pos (f.pow n).d_pos (mvpoly_lt_of_prime_lem a)).trans_eq ((f.pow n).mvpoly_eq_lem_14 b.1).2.symm)
    choose t t1 t2 using fun n => UniqueFactorizationMonoid.exists_mem_factors_of_dvd aux_sym_4746 (p1 n).irreducible
      (hG _ (p1 n) (up E n _ a b (p2 n)))
    obtain ⟨i, j, aux_sym_9412, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := t) t1 (Multiset.finite_toSet _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt aux_sym_9412
    exact ⟨k + 1, k.succ_pos, cp i (p i) _ E (p1 i) a (p2 i) (by
      rw [← aux_eq_lem_874, ← add_assoc]; exact ((t2 i).trans ((Associated.of_eq e).trans (t2 _).symm)).dvd.trans (p2 _))⟩
  have fx : ∀ E l, Prime E → AuxNs3358 f E → E ∣ (f.pow l).pull E → ∃ c, c ≠ 0 ∧ (f.pow l).pull E = C c * E ^ (f.pow l).d :=
    fun E l a b h => ne_zero_of_prime_lem_4 _ a b.1 fun p c d => by
      obtain ⟨l', aux_sym_7933, h'⟩ := aux_sym_5201 p c (up E l p a b d)
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_lt aux_sym_7933
      refine (a.associated_of_dvd c (cp (l + l * l') p p E c a (by
        rw [aux_eq_lem_874]; exact d.trans (map_dvd _ (aux_lem_17798 h l'))) ?_)).symm
      rw [show l + l * l' = (0 + l' + 1) * l by ring]
      exact aux_lem_17798 h' l
  have jp : ∀ p, p ∣ f.aux_sym_211 → AuxNs3358 f p := fun p h => ⟨hj.1.aux_sym_339 h, fun E a b => hj.2 E a (b.trans h)⟩
  obtain ⟨q, hq, dq⟩ := ex _ hj.1.1 (by rw [f.aux_lem_28674.totalDegree hj.1.1]; omega)
  by_cases u : ∀ p, Prime p → AuxNs3358 f p → Associated p q
  · obtain ⟨c, -, hc⟩ := ne_zero_of_prime_lem_4 f hq (jp q dq).1 fun p a b => u p a (up q 1 p hq (jp q dq) (by rwa [f.aux_eq_lem_114]))
    obtain ⟨k, hk⟩ := exists_of_prime_lem_6 hj.1.1 fun p a b => u p a (jp p b)
    exact absurd hk (one κ f d2 q c k hq (jp q dq).1 hc)
  obtain ⟨p, hp, pp, aux_sym_2268⟩ : ∃ p, Prime p ∧ AuxNs3358 f p ∧ ¬ Associated p q := by
    by_contra! c
    exact u c
  obtain ⟨l, aux_sym_7933, h⟩ := aux_sym_5201 p hp pp
  obtain ⟨l', h_step_44865, h'⟩ := aux_sym_5201 q hq (jp q dq)
  obtain ⟨c, c0, hc⟩ := fx p _ hp pp (aux_lem_17798 h l')
  obtain ⟨c', h_step_5013, hc'⟩ := fx q (l * l') hq (jp q dq) (by rw [mul_comm l]; exact aux_lem_17798 h' l)
  have aux_sym_1531 := (f.pow (l * l')).d_pos
  refine ⟨l * l', p.totalDegree * q.totalDegree, ![p ^ q.totalDegree, q ^ p.totalDegree], ⟨fun i => C (![c ^ q.totalDegree,
    c' ^ p.totalDegree] i) * X i ^ (f.pow (l * l')).d, _, aux_sym_1531, fun i => (isHomogeneous_X_pow i _).C_mul _, fun y hy => funext fun i => ?_⟩,
    mul_pos aux_sym_7933 h_step_44865, (d2.trans (Nat.le_self_pow (mul_pos aux_sym_7933 h_step_44865).ne' _)).trans_eq (f.aux_eq_lem_5288 _).symm, Fin.forall_fin_two.2 (by
      simp only [Matrix.cons_val]
      exact ⟨pp.1.2.pow _, by rw [mul_comm]; exact (jp q dq).1.2.pow _⟩), (LinearIndependent.pair_iff' (pow_ne_zero _ hp.ne_zero)).2 fun a e => aux_sym_2268
        (hp.associated_of_dvd hq (hp.dvd_of_dvd_pow (n := p.totalDegree) ?_)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := hy i
    rw [map_mul, map_pow, eval_C, eval_X] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (by fin_cases i <;> simp [c0, h_step_5013]))
  · rw [← e, smul_eq_C_mul]
    exact (dvd_pow_self p (mvpoly_lt_of_prime_lem hq).ne').mul_left _
  all_goals
    simp only [Matrix.cons_val, map_pow, map_mul, hc, hc', bind₁_C_right, bind₁_X_right]
    rw [mul_pow, pow_right_comm]

end aux_sym_10004.AuxNs3998
