import Proofs.CoreArithmetic.CoreArithmeticNs626CoreArithmeticEq
set_option autoImplicit false
set_option pp.maxSteps 25
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs626
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem combinatorics_graph_eq_lem_34 (u0 : IsArtinGaloisEqPred1428) (convexMeasureDef_422 : IsFinrankEqPred26) (matrixDef_726 : cardSumZmodDef) (sub : IsMatrixLinearEqPred912) (core_arithmetic_eq_lem_24986 : IsMatrixLinearMemPred18) (coeff_nat_deg_sum_mem_lem_24 : IsCoeffLePred20) (core_arithmetic_eq_lem_16304 : IsSumIffPred6) (new : IsCoprimeExistsPred8) : IsDetValSumExistsPred := by
  intro T m V p G s g Φ x I τ A π S₀ matrix_linear_le_of_matrix_lem_2 mp x1 dt o le polynomial_rings_eq_lem_4404 pi hS
  obtain ⟨⟨c, mvpoly_poly_tot_deg_exists_lem_18⟩, ⟨pb, fx⟩, fr⟩ := matrix_linear_le_of_matrix_lem_2
  obtain ⟨γ, g1, g2⟩ := artinGaloisDef_1432 convexMeasureDef_422 T
  obtain ⟨k, hk, n⟩ := coeff_sum_exists_lem_2 c
  obtain ⟨lt, h_eq_hyp_8246, h_step_hyp_35446⟩ := core_arithmetic_eq_zero_lem_1046 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have ex : ∀ f, T.ev x (Φ f) = T.ev x f := fun f => by rw [pb, fx]
  have artin_galois_exists_lem_488 := (coeff_nat_deg_sum_mem_lem_24 T m V p G x I τ c).1 mvpoly_poly_tot_deg_exists_lem_18
  obtain ⟨S, hs⟩ : ∃ S : Subring ℂ, ∀ a, a ∈ S ↔ a ∈ V ∧ a ∈ AlgebraicNumbers := ⟨V.toSubring ⊓ AlgebraicNumbers.toSubfield.toSubring, fun _ => Iff.rfl⟩
  obtain ⟨l, -, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := artin_galois_le_lem_2234 (S := S) (a := (Fin.cons 0 .X : Fin (T.n + 1) → MvPowerSeries (Fin T.n) ℂ))
    (Fin.cases (map_zero _) constantCoeff_X) (Fin.cases (zero_mem _) artin_galois_exists_lem_666)
  obtain ⟨τ', hτ⟩ : ∃ τ' : T.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin T.n) ℂ, ∀ f, τ' f = l (τ f) := ⟨l.comp τ, fun _ => rfl⟩
  have t0 : τ' (m.z (I 0)) = 1 := by rw [hτ, c.2.2.2, core_arithmetic_le_lem_1308, x1, map_one]; exact add_zero _
  have tb : ∀ b : Fin T.n, τ' (m.z (I b.succ)) = C (T.ev x (m.z (I b.succ))) + .X b := fun b => by rw [hτ, c.2.2.2, core_arithmetic_le_lem_1308]; rfl
  have prod_eq_of_matrix_sum_lem : ∀ f, constantCoeff (τ' f) = T.ev x f := fun f => by rw [hτ, l1, c.2.2.1]
  have h_mem_hyp_1224 : ∀ {f}, PolynomialRingsNs1006 V (τ f) → τ' f ∈ IsTendstoNeZeroPred2 S _ := fun {f} h => hτ f ▸ sqrtNormIntegralDef _ (coeff_iff_lem_38.2 fun a => (hs _).2 ⟨h a, artin_galois_exists_lem_488 f a⟩)
  have t1 : ∀ (b : Fin T.n) f, coeff (.single b 1) (τ' f) = coeff (.single b.succ 1) (τ f) := fun b f => by
    have : coeff (.single b 1) (τ' f) = ∑ b', coeff (.single b' 1) (τ f) * coeff (.single b 1) (τ' (m.z (I b'))) :=
      matrix_eq_lem_36 u0 G c (.mk' (fun f => coeff (.single b 1) (τ' f)) fun f g => by simp only [map_add]) (fun f g => by
        simp only [AddMonoidHom.mk'_apply, map_mul, coeff_eq_zero_lem_232, prod_eq_of_matrix_sum_lem]) (fun a => by simp only [AddMonoidHom.mk'_apply, core_arithmetic_eq_lem_4428, coeff_eq_zero_lem_298]) f
    rw [this, Fin.sum_univ_succ, t0, ← map_one C, coeff_eq_zero_lem_298]
    simp [tb, coeff_eq_zero_lem_298, coeff_eq_lem_422]
  obtain ⟨h', h1, h2⟩ := artin_galois_exists_lem_710 (h_mem_hyp_1224 (fr (I 0)).1) (by rw [prod_eq_of_matrix_sum_lem, ex, x1])
  have h3 : constantCoeff h' = 1 := by simpa only [map_mul, prod_eq_of_matrix_sum_lem, ex, x1, one_mul, map_one] using congrArg constantCoeff h2
  have hψ : ∀ b : Fin T.n, ∃ ψ ∈ IsTendstoNeZeroPred2 S (Fin T.n), MvPowerSeries.X b ^ p + p • ψ =
      τ' (Φ (m.z (I b.succ))) * h' - C (T.ev x (m.z (I b.succ))) := fun b => by
    obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ : ∃ N ∈ IsTendstoNeZeroPred2 S (Fin T.n), p * N = τ' (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) :=
      ⟨l (τ (Φ (m.z (I b.succ)) * m.z (I 0) ^ p - Φ (m.z (I 0)) * m.z (I b.succ) ^ p) * C (p : ℂ)⁻¹), sqrtNormIntegralDef _ (coeff_iff_lem_38.2 fun a => (hs _).2 (by
        rw [coeff_mul_C, ← div_eq_mul_inv]; exact ⟨mp _ _ a, div_mem (artin_galois_exists_lem_488 _ a) (natCast_mem _ p)⟩)), by
        rw [hτ, ← map_natCast l, ← map_mul, mul_left_comm, ← map_natCast C, ← map_mul, mul_inv_cancel₀ p0, map_one, mul_one]⟩
    have convexMeasureDef_106 := congrArg (fun F => (C (constantCoeff F) : MvPowerSeries (Fin T.n) ℂ)) polynomial_rings_not_lem_24
    simp only [map_mul, map_sub, map_pow, map_natCast, prod_eq_of_matrix_sum_lem, ex, x1, map_one] at convexMeasureDef_106
    simp only [map_mul, map_sub, map_pow, t0, tb] at polynomial_rings_not_lem_24
    have a1 : C (T.ev x (m.z (I b.succ))) ∈ IsTendstoNeZeroPred2 S (Fin T.n) := artin_galois_mem_lem_1090 ((hs _).2 ⟨c.1.1 _, mvpoly_poly_tot_deg_exists_lem_18 _⟩)
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq G.1 (⟨_, a1⟩ : IsTendstoNeZeroPred2 S (Fin T.n)) ⟨_, artin_galois_exists_lem_666 b⟩
    replace hr : (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p = C (T.ev x (m.z (I b.succ))) ^ p + MvPowerSeries.X b ^ p +
      (p : MvPowerSeries (Fin T.n) ℂ) * C (T.ev x (m.z (I b.succ))) * MvPowerSeries.X b * r.1 := congrArg Subtype.val hr
    refine ⟨_, add_mem (sub_mem (mul_mem n1 h1) (artin_galois_mem_lem_1090 (a := constantCoeff N) (coeff_iff_lem_38.1 n1 0))) (mul_mem (mul_mem a1 (artin_galois_exists_lem_666 b)) r.2), ?_⟩
    rw [nsmul_eq_mul]
    linear_combination h' * polynomial_rings_not_lem_24 - convexMeasureDef_106 - (C (T.ev x (m.z (I b.succ))) + MvPowerSeries.X b) ^ p * h2 - hr
  choose ψ witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using hψ
  have matrix_linear_ne_zero_lem_334 : ∀ b, constantCoeff (MvPowerSeries.X b ^ p + p • ψ b) = 0 := fun b => by
    simp only [core_arithmetic_exists_lem_182, map_sub, map_mul, prod_eq_of_matrix_sum_lem, ex, h3, constantCoeff_C, mul_one, sub_self]
  have core_arithmetic_exists_lem_1208 : ∀ b d, coeff (.single d 1) (ψ b) = ((p : ℂ)⁻¹ • matrixLinearDef_510 x I τ Φ) b d := fun b d => by
    have a := congrArg (coeff (.single d 1)) (core_arithmetic_exists_lem_182 b)
    have a' := congrArg (coeff (.single d 1)) h2
    rw [map_add, coeff_X_pow, if_neg (fun e => G.1.one_lt.ne (by simpa using congrArg Finsupp.degree e)), map_nsmul, map_sub,
      coeff_eq_zero_lem_298, coeff_eq_zero_lem_232, prod_eq_of_matrix_sum_lem, ex, h3, t1, nsmul_eq_mul] at a
    rw [coeff_eq_zero_lem_232, prod_eq_of_matrix_sum_lem, ex, x1, h3, t1, ← map_one C, coeff_eq_zero_lem_298] at a'
    refine (eq_inv_mul_iff_mul_eq₀ p0).2 ?_
    rw [matrixLinearDef_510, of_apply]
    linear_combination a + T.ev x (m.z (I b.succ)) * a'
  obtain ⟨ε, e1, e2, matrix_linear_eq_lem_9940⟩ := new V p T.n π ψ S₀ (IsTendstoNeZeroPred2 S _) G.1 lt pi (fun F => coeff_iff_lem_38.trans ((forall_congr' fun a => hs _).trans forall_and))
    (fun b => ⟨witt_subspace_eq_lem_336 b, by simpa [G.1.ne_zero] using matrix_linear_ne_zero_lem_334 b, (hS b).1, (hS b).2.1, by simp only [core_arithmetic_exists_lem_1208]; exact (hS b).2.2⟩)
    (by simp only [core_arithmetic_exists_lem_1208]; exact dt)
  have mvpoly_poly_card_le_lem_30 : ∀ f ∈ T.polynomial_rings_exists_lem A, ∃ j : ℕ, p ^ j * f ∈ m.B V A := fun f h => ((matrixDef_726 T m V p G).2.1 f).1.imp fun j i =>
    Subring.subset_closure ⟨fun a k => by rw [map_mul, map_pow, map_natCast, h a k], i⟩
  obtain ⟨a, ha⟩ : ∃ a : T.R →ₐ[AlgebraicNumbers] ℂ, ∀ f h, a f = ε ⟨τ' f, h⟩ := by
    obtain ⟨a, ha⟩ := artin_galois_eq_lem_6390 ((IsTendstoNeZeroPred2 S _).comap τ'.toRingHom) (ε.comp (τ'.toRingHom.restrict _ _ fun _ h => h)) (p := p)
      (map_natCast (algebraMap AlgebraicNumbers T.R) p ▸ (Nat.cast_ne_zero.2 G.1.ne_zero : (p : AlgebraicNumbers) ≠ 0).isUnit.map _) p0 fun f =>
        ((matrixDef_726 T m V p G).2.1 f).1.imp fun j i => i.map_of_comp_eq (Subring.inclusion fun f h => h_mem_hyp_1224 (polynomial_rings_eq_lem_4404 f (core_arithmetic_mem_lem_118 le h)))
          (RingHom.id _) rfl
    refine ⟨⟨a, fun d => ?_⟩, fun f h => ha ⟨f, h⟩⟩
    obtain ⟨j, hj⟩ := mvpoly_poly_card_le_lem_30 _ fun a _ => (T.ρ a).commutes d
    have := (ha ⟨_, h_mem_hyp_1224 (polynomial_rings_eq_lem_4404 _ hj)⟩).trans (e1 _ (p ^ j * d.1) (show τ' (p ^ j * algebraMap AlgebraicNumbers T.R d) = _ by
      simp only [map_mul, map_pow, map_natCast, core_arithmetic_eq_lem_4428]))
    simp only [map_mul, map_pow, map_natCast] at this
    exact mul_left_cancel₀ (pow_ne_zero j p0) this
  obtain ⟨L, h_eq_hyp_7516, L1, L2, ArtinGaloisNs1838⟩ := artin_galois_le_lem_2234 matrix_linear_ne_zero_lem_334 fun b => add_mem (pow_mem (artin_galois_exists_lem_666 b) p) (nsmul_mem (witt_subspace_eq_lem_336 b) p)
  have sc : ∀ {B : Type} [CommRing B] [Algebra AlgebraicNumbers B] (b : T.R →ₐ[AlgebraicNumbers] B) (t : B) j u, T.PolynomialRingsNs64 j u →
      (Polynomial.aevalTower b t).comp γ u = b u * t ^ j := fun b t j u d =>
    (congrArg (Polynomial.aevalTower b t) (g2 j u d)).trans (Polynomial.eval₂_monomial _ _)
  have key : ∀ j u, T.PolynomialRingsNs64 j u → τ' (Φ u) * h' ^ j = L (τ' u) := fun j u d => by
    refine (sc (τ'.comp Φ.toAlgHom) h' j u d).symm.trans ((sub T m V p G k hk x I τ n c.2.2 _ _ (fun f => ?_) u).trans
      (Eq.trans ?_ (sub T m V p G k hk x I τ n c.2.2 _ (L.comp τ') (fun f => (L1 _).trans (prod_eq_of_matrix_sum_lem f)) u).symm))
    · exact (Polynomial.hom_eval₂ (γ f) _ constantCoeff h').trans ((congrArg₂ (fun a b => (γ f).eval₂ a b)
        (RingHom.ext fun f => (prod_eq_of_matrix_sum_lem _).trans (ex f)) h3).trans (g1 f x))
    · refine congrArg (subst · (τ u)) (funext fun b => congrArg (· - _) ((sc _ _ 1 _ (m.matrix_linear_mem_lem_1776 _)).trans ?_))
      show τ' (Φ _) * h' ^ 1 = L (τ' _)
      refine Fin.cases ?_ (fun b => ?_) b
      · rw [t0, map_one, pow_one, h2]
      · rw [tb, ArtinGaloisNs1838, core_arithmetic_exists_lem_182, pow_one, add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, t = ε ⟨h', h1⟩ := ⟨_, rfl⟩
  have convexMeasureDef_372 : ∀ j, ∀ u ∈ m.B V A, T.PolynomialRingsNs64 j u → a (Φ u) * t ^ j = T.ev x u := fun j u b d => by
    have mem : τ' (Φ u) ∈ IsTendstoNeZeroPred2 S _ := by
      rw [← mul_one (τ' _), ← one_pow j, ← h2, mul_pow, mul_left_comm, key j u d]
      exact mul_mem (pow_mem (h_mem_hyp_1224 (fr _).1) j) (L2 _ (h_mem_hyp_1224 (polynomial_rings_eq_lem_4404 u b)))
    rw [ha _ mem, ht, ← map_pow ε, ← map_mul ε, ← prod_eq_of_matrix_sum_lem]
    exact e2 _ ⟨_, h_mem_hyp_1224 (polynomial_rings_eq_lem_4404 u b)⟩ ((key j u d).trans (h_eq_hyp_7516 _))
  have matrix_le_lem_204 := fun i => convexMeasureDef_372 1 _ (core_arithmetic_mem_lem_118 le (zmodZmodDef_140 m V i).2) (m.matrix_linear_mem_lem_1776 i)
  have h_eq_hyp_5686 : t ≠ 0 := fun z => by
    have := (matrix_le_lem_204 (I 0)).trans x1
    rw [z, pow_one, mul_zero] at this
    exact zero_ne_one this
  have artin_galois_eq_lem_1714 : t ∈ AlgebraicNumbers := by
    have := artin_galois_mem_lem_454 matrixDef_726 G ((Polynomial.aevalTower (a.comp Φ.toAlgHom) t).comp γ) (fun i => Set.mem_of_eq_of_mem
      ((sc _ _ 1 _ (m.matrix_linear_mem_lem_1776 i)).trans (matrix_le_lem_204 i)) (mvpoly_poly_tot_deg_exists_lem_18 i)) (Φ.symm (m.z (I 0)))
    rwa [sc _ _ 1 _ (core_arithmetic_eq_lem_19954 (s := s⁻¹) (g := g⁻¹) (fun y f => by
      rw [← Φ.apply_symm_apply f, pb, T.polynomialRingsDef_124, smul_inv_smul, smul_inv_smul, Φ.symm_apply_apply]) (m.matrix_linear_mem_lem_1776 _)), show a.comp Φ.toAlgHom
        (Φ.symm _) = 1 from (congrArg a (Φ.apply_symm_apply _)).trans ((ha _ (t0 ▸ one_mem _)).trans (e1 _ 1
          (t0.trans (map_one C).symm))), one_mul, pow_one] at this
  have artin_galois_le_lem_2152 : ∀ f, a f ∈ AlgebraicNumbers := fun f => Φ.apply_symm_apply f ▸ artin_galois_mem_lem_454 matrixDef_726 G (a.comp Φ.toAlgHom) (fun i => Set.mem_of_eq_of_mem
    (eq_div_of_mul_eq (pow_ne_zero 1 h_eq_hyp_5686) (matrix_le_lem_204 i)) (div_mem (mvpoly_poly_tot_deg_exists_lem_18 i) (pow_mem artin_galois_eq_lem_1714 1))) (Φ.symm f)
  have norm_le_lem_740 : ∀ f, PolynomialRingsNs1006 V (τ f) → V.valuation ((a f - T.ev x f) / π - ∑ d : Fin T.n, coeff (.single d.succ 1) (τ f) * S₀ d) < 1 :=
    fun f h => by simpa only [← ha, prod_eq_of_matrix_sum_lem, t1] using matrix_linear_eq_lem_9940 ⟨_, h_mem_hyp_1224 h⟩ (ha f _ ▸ artin_galois_le_lem_2152 f)
  obtain ⟨y, hy⟩ := (core_arithmetic_eq_lem_24986 T m _ ((T.up A o).2.1 _ ((T.up A o).2.2 g⁻¹))).2 a (c.1.2.imp fun d e => ⟨e.1, fun z => by
    have i := polynomial_rings_eq_lem_4404 (m.prod_eq_lem_2 d) (core_arithmetic_mem_lem_118 le (prod_mem fun i _ => pow_mem (zmodZmodDef_140 m V i).2 _))
    have := coeff_exists_lem_14 h_step_hyp_35446 (add_mem (matrix_linear_mem_lem_698 (norm_le_lem_740 _ i)) (sum_mem fun d (_ : d ∈ Finset.univ) => mul_mem (i (.single d.succ 1)) (hS d).1))
    rw [sub_add_cancel, mul_div_cancel₀ _ h_eq_hyp_8246, z, zero_sub, Valuation.map_neg] at this
    exact this.ne e.2⟩)
  have core_arithmetic_le_lem_1694 : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ev y f = a f := fun f h => (hy f fun b k => h b k.1).symm
  have matrixMatrixDef_114 := fun f => ((core_arithmetic_eq_lem_16304 T m V p G).2 A f).1.1
  refine ⟨y, (m.sep A o le x ((Units.mk0 t h_eq_hyp_5686 * s) • g • y) fun f h => ?_).imp fun b e => ⟨e.1, _, e.2⟩,
    fun i => core_arithmetic_le_lem_1694 _ (matrixMatrixDef_114 _ (core_arithmetic_mem_lem_118 le (zmodZmodDef_140 m V i).2)).1 ▸ artin_galois_le_lem_2152 _, fun f h i => core_arithmetic_le_lem_1694 f h ▸ norm_le_lem_740 f i⟩
  obtain ⟨j, hj⟩ := mvpoly_poly_card_le_lem_30 f h
  obtain ⟨N, u, u1, core_arithmetic_eq_lem_20322⟩ := ((core_arithmetic_eq_lem_16304 T m V p G).2 A _).2 hj
  have : T.ev ((Units.mk0 t h_eq_hyp_5686 * s) • g • y) (p ^ j * f) = T.ev x (p ^ j * f) := by
    rw [core_arithmetic_eq_lem_20322, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← convexMeasureDef_372 i _ (u1 i).2 (u1 i).1, mul_comm, hy _ (by
      rintro _ ⟨-, b, k, rfl⟩
      exact core_arithmetic_eq_lem_25726 convexMeasureDef_422 pb (by simpa [mul_assoc] using (matrixMatrixDef_114 _ (u1 i).2).1 b k)), pb]
    exact (u1 i).1 _ _
  simp only [map_mul, map_pow, map_natCast] at this
  exact mul_left_cancel₀ (pow_ne_zero j p0) this

end PureShimura.MatrixLinearNs832.CoreArithmeticNs626
