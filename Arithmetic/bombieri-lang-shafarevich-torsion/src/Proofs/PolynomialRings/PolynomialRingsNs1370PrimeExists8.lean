import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial PolynomialRingsNs
variable {κ : Type} [Field κ]

theorem prime_exists_lem_8 (f : ArtinGaloisNs82 κ 2) (m n : ℕ) (A : MatrixLinearNs2040 κ 2) : (f.pow (m + n)).pull A = (f.pow m).pull ((f.pow n).pull A) := by
  rw [ArtinGaloisNs82.abs_eq_lem_24, ArtinGaloisNs82.matrix_linear_eq_lem_8762]
theorem polynomial_rings_exists_of_prime_lem_10 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q A : R} (PolynomialRingsNs498 : A ≠ 0)
    (h : ∀ p, Prime p → p ∣ A → Associated p q) : ∃ k, Associated A (q ^ k) := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl PolynomialRingsNs498
  | h₂ u hu => exact ⟨0, by rwa [pow_zero, associated_one_iff_isUnit]⟩
  | h₃ a p a0 hp ih =>
    obtain ⟨k, hk⟩ := ih a0 fun p' b c => h p' b (c.mul_left _)
    exact ⟨k + 1, pow_succ' q k ▸ (h p hp (dvd_mul_right _ _)).mul_mul hk⟩
theorem tot_deg_lt_of_prime_lem {E : MatrixLinearNs2040 κ 2} (h : Prime E) : 0 < E.totalDegree := Nat.pos_of_ne_zero fun z => by
  rw [totalDegree_eq_zero_iff_eq_C] at z
  exact h.not_isUnit (z ▸ (Ne.isUnit fun e => h.ne_zero (z.trans (by simp [e]))).map C)
theorem prime_abs_exists_lem_4 {f : ArtinGaloisNs82 κ 2} {q : MatrixLinearNs2040 κ 2} {l : ℕ} (h : q ∣ (f.pow l).pull q) (n : ℕ) : q ∣ (f.pow (l * n)).pull q := by
  induction n with
  | zero => rw [mul_zero, ArtinGaloisNs82.matrix_linear_eq_lem_4376, ArtinGaloisNs82.deriv_sum_eq_lem_24]
  | succ n ih => rw [Nat.mul_succ, prime_exists_lem_8]; exact ih.trans (map_dvd _ h)
variable [IsAlgClosed κ]
theorem polynomial_rings_exists_of_prime_lem_4 (g : ArtinGaloisNs82 κ 2) {E : MatrixLinearNs2040 κ 2} (hE : Prime E) (artinGaloisDef_1418 : PolynomialRingsNs232 E) (h : ∀ p, Prime p → p ∣ g.pull E → Associated p E) :
    ∃ c, c ≠ 0 ∧ g.pull E = C c * E ^ g.d := by
  have F := g.tot_deg_ne_zero_lem_4 artinGaloisDef_1418
  obtain ⟨k, u, hu⟩ := (polynomial_rings_exists_of_prime_lem_10 F.1.1 h).imp fun _ => Associated.symm
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [hc, mul_comm] at hu
  have := (hu ▸ (artinGaloisDef_1418.2.pow k).C_mul c :).totalDegree F.1.1
  rw [F.2, mul_comm] at this
  exact ⟨c, c0.ne_zero, by rw [← hu, Nat.eq_of_mul_eq_mul_left (tot_deg_lt_of_prime_lem hE) this]⟩

theorem polynomial_rings_prop_of_prime_lem_8 (core_arithmetic_eq_of_prime_lem_4 : PrimeBijStruct) (one : CombinatoricsGraphNs6 fun _ _ f => ∀ q c k, Prime q → PolynomialRingsNs232 q → f.pull q = C c * q ^ f.d →
    ¬ Associated f.matrix_linear_eq_lem_128 (q ^ k)) : IsArtinGaloisEqPred908 := fun κ _ _ _ f d2 hj => or_iff_not_imp_left.2 fun nm => by
  classical
  obtain ⟨G, MatrixLinearNs1222, hG⟩ : ∃ G : MatrixLinearNs2040 κ 2, G ≠ 0 ∧ ∀ E, Prime E → MatrixLinearNs1334 f E → E ∣ G := by
    by_contra! c
    exact nm c
  have up : ∀ E l p, Prime E → MatrixLinearNs1334 f E → p ∣ (f.pow l).pull E → MatrixLinearNs1334 f p := fun E l p a b c => by
    obtain ⟨q, m, h1, h2⟩ := b.2 E a dvd_rfl
    exact ⟨((f.pow l).tot_deg_ne_zero_lem_4 b.1).1.polynomial_rings_eq_lem_88 c, fun E' _ d => ⟨q, l + m, h1, by
      rw [prime_exists_lem_8]; exact (d.trans c).trans (map_dvd _ h2)⟩⟩
  have cp : ∀ l (p A E : MatrixLinearNs2040 κ 2), Prime p → Prime E → p ∣ (f.pow l).pull E → p ∣ (f.pow l).pull A → E ∣ A := fun l p A E a b c d =>
    by_contra fun n => a.not_isUnit ((core_arithmetic_eq_of_prime_lem_4.1 κ 2 _).2 _ _ (b.irreducible.isRelPrime_iff_not_dvd.2 n) c d)
  have ex : ∀ A : MatrixLinearNs2040 κ 2, A ≠ 0 → 0 < A.totalDegree → ∃ p, Prime p ∧ p ∣ A := fun A a b =>
    (WfDvdMonoid.exists_irreducible_factor (fun u => b.ne' (isUnit_iff_totalDegree_of_isReduced.1 u).2) a).imp
      fun _ h => ⟨h.1.prime, h.2⟩
  have convex_measure_exists_lem_240 : ∀ E, Prime E → MatrixLinearNs1334 f E → ∃ l, 0 < l ∧ E ∣ (f.pow l).pull E := fun E a b => by
    choose p p1 p2 using fun n => ex _ ((f.pow n).tot_deg_ne_zero_lem_4 b.1).1.1 
      ((mul_pos (f.pow n).d_pos (tot_deg_lt_of_prime_lem a)).trans_eq ((f.pow n).tot_deg_ne_zero_lem_4 b.1).2.symm)
    choose t t1 t2 using fun n => UniqueFactorizationMonoid.exists_mem_factors_of_dvd MatrixLinearNs1222 (p1 n).irreducible
      (hG _ (p1 n) (up E n _ a b (p2 n)))
    obtain ⟨i, j, mvpolyPolyAbsDef_78, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := t) t1 (Multiset.finite_toSet _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt mvpolyPolyAbsDef_78
    exact ⟨k + 1, k.succ_pos, cp i (p i) _ E (p1 i) a (p2 i) (by
      rw [← prime_exists_lem_8, ← add_assoc]; exact ((t2 i).trans ((Associated.of_eq e).trans (t2 _).symm)).dvd.trans (p2 _))⟩
  have fx : ∀ E l, Prime E → MatrixLinearNs1334 f E → E ∣ (f.pow l).pull E → ∃ c, c ≠ 0 ∧ (f.pow l).pull E = C c * E ^ (f.pow l).d :=
    fun E l a b h => polynomial_rings_exists_of_prime_lem_4 _ a b.1 fun p c d => by
      obtain ⟨l', convexMeasureDef_642, h'⟩ := convex_measure_exists_lem_240 p c (up E l p a b d)
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_lt convexMeasureDef_642
      refine (a.associated_of_dvd c (cp (l + l * l') p p E c a (by
        rw [prime_exists_lem_8]; exact d.trans (map_dvd _ (prime_abs_exists_lem_4 h l'))) ?_)).symm
      rw [show l + l * l' = (0 + l' + 1) * l by ring]
      exact prime_abs_exists_lem_4 h' l
  have jp : ∀ p, p ∣ f.matrix_linear_eq_lem_128 → MatrixLinearNs1334 f p := fun p h => ⟨hj.1.polynomial_rings_eq_lem_88 h, fun E a b => hj.2 E a (b.trans h)⟩
  obtain ⟨q, hq, dq⟩ := ex _ hj.1.1 (by rw [f.matrix_det_deriv_eq_lem_26.totalDegree hj.1.1]; omega)
  by_cases u : ∀ p, Prime p → MatrixLinearNs1334 f p → Associated p q
  · obtain ⟨c, -, hc⟩ := polynomial_rings_exists_of_prime_lem_4 f hq (jp q dq).1 fun p a b => u p a (up q 1 p hq (jp q dq) (by rwa [f.matrix_linear_eq_lem_90]))
    obtain ⟨k, hk⟩ := polynomial_rings_exists_of_prime_lem_10 hj.1.1 fun p a b => u p a (jp p b)
    exact absurd hk (one κ f d2 q c k hq (jp q dq).1 hc)
  obtain ⟨p, hp, pp, sum_le_lem_288⟩ : ∃ p, Prime p ∧ MatrixLinearNs1334 f p ∧ ¬ Associated p q := by
    by_contra! c
    exact u c
  obtain ⟨l, convexMeasureDef_642, h⟩ := convex_measure_exists_lem_240 p hp pp
  obtain ⟨l', h_step_hyp_50664, h'⟩ := convex_measure_exists_lem_240 q hq (jp q dq)
  obtain ⟨c, c0, hc⟩ := fx p _ hp pp (prime_abs_exists_lem_4 h l')
  obtain ⟨c', h_ne_zero_hyp_170, hc'⟩ := fx q (l * l') hq (jp q dq) (by rw [mul_comm l]; exact prime_abs_exists_lem_4 h' l)
  have CoreArithmeticNs646 := (f.pow (l * l')).d_pos
  refine ⟨l * l', p.totalDegree * q.totalDegree, ![p ^ q.totalDegree, q ^ p.totalDegree], ⟨fun i => C (![c ^ q.totalDegree,
    c' ^ p.totalDegree] i) * X i ^ (f.pow (l * l')).d, _, CoreArithmeticNs646, fun i => (isHomogeneous_X_pow i _).C_mul _, fun y hy => funext fun i => ?_⟩,
    mul_pos convexMeasureDef_642 h_step_hyp_50664, (d2.trans (Nat.le_self_pow (mul_pos convexMeasureDef_642 h_step_hyp_50664).ne' _)).trans_eq (f.abs_eq_lem_504 _).symm, Fin.forall_fin_two.2 (by
      simp only [Matrix.cons_val]
      exact ⟨pp.1.2.pow _, by rw [mul_comm]; exact (jp q dq).1.2.pow _⟩), (LinearIndependent.pair_iff' (pow_ne_zero _ hp.ne_zero)).2 fun a e => sum_le_lem_288
        (hp.associated_of_dvd hq (hp.dvd_of_dvd_pow (n := p.totalDegree) ?_)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := hy i
    rw [map_mul, map_pow, eval_C, eval_X] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (by fin_cases i <;> simp [c0, h_ne_zero_hyp_170]))
  · rw [← e, smul_eq_C_mul]
    exact (dvd_pow_self p (tot_deg_lt_of_prime_lem hq).ne').mul_left _
  all_goals
    simp only [Matrix.cons_val, map_pow, map_mul, hc, hc', bind₁_C_right, bind₁_X_right]
    rw [mul_pow, pow_right_comm]

end ArtinGaloisNs2890.PolynomialRingsNs1370
