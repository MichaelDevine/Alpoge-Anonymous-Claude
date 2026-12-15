import Proofs.CoreArithmetic.PLt142

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : LinearRecurrenceNs94 T} {q : ℕ}

theorem artin_galois_mem_lem_1212 {S : Type} [CommRing S] [Algebra AlgebraicNumbers S] (a b : T.R →ₐ[AlgebraicNumbers] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem mvpoly_poly_tot_deg_le_lem_20 (x : T.X) (b : PolynomialRingsNs1260 s g Φ) (l : m.ConvexMeasureSitesNs A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.polynomial_rings_exists_lem A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.polynomial_rings_exists_lem A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.polynomial_rings_exists_lem (AbelianHeightsNs16 m (submoduleDef_176 m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := card_le_lem_14 (m := m) (H := AbelianHeightsNs16 m (submoduleDef_176 m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (core_arithmetic_le_lem_1346 l.op g))
  choose γ' r q using fun i => (core_arithmetic_eq_lem_24986 T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (artin_galois_mem_lem_1212 (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[AlgebraicNumbers] T.R) (.id _ _) fun j => Φ.injective ((matrix_linear_eq_lem_6188 b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, matrix_linear_eq_lem_6188 b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgebraicNumbers) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, artin_galois_mem_lem_1026 x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : AlgebraicNumbers)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (SchemesCurvesNs450 _).smul_mem
    (h3 _ ((SchemesCurvesNs450 _).mul_mem (submodule_matrix_exists_lem_4 inf_le_left hf) (submodule_matrix_exists_lem_4 inf_le_right (core_arithmetic_eq_lem_25726 b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul AlgebraicNumbers, inv_smul_smul₀ n0]
theorem polynomial_rings_eq_lem_674 {σ : Type} {c : ℂ} (h : c ∈ V) : PolynomialRingsNs1006 V (C c : MvPowerSeries σ ℂ) := coeff_iff_lem_94.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem artin_galois_eq_lem_7716 (B : CoreArithmeticNs3758 m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem artin_galois_eq_lem_174 (G : ArtinGaloisNs636 m V p) (B : CoreArithmeticNs3758 m V q s g Φ x I τ) {f : T.R} (h : PolynomialRingsNs1006 V (τ f)) : PolynomialRingsNs1006 V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := coeff_sum_exists_lem_2 B.matrix_linear_eq_lem_3254.1
  have t := B.matrix_linear_eq_lem_3254.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (artin_galois_eq_lem_7716 B f)
  exact coeff_iff_lem_94.1 ((core_arithmetic_prop_lem_12 T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)) a f).symm.subst (motive := (· ∈ IsCoreArithmeticIffPred80 V _))
    (core_arithmetic_mem_of_inj_lem Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (coeff_iff_lem_94.2 (B.fr _).1) (coeff_iff_lem_94.2 (polynomial_rings_eq_lem_674 (B.matrix_linear_eq_lem_3254.1.1.1 _))))
      (coeff_iff_lem_94.2 h)))
theorem mvpoly_poly_tot_deg_exists_lem_18 (pu : IsPrimeCoeffValExistsPred) (inj : AbsStruct34) : CoreArithmeticNs1730 := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.matrix_linear_eq_lem_3254
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, core_arithmetic_eq_lem_23628, h7⟩ := convex_measure_eq_lem_128 G c r (artin_galois_eq_lem_7716 B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, matrixLinearDef_184, e⟩ := galois_finrank_card_le_lem_4 T m A l d k
  obtain ⟨t1, t2, -⟩ := core_arithmetic_mem_lem_900 c.2.2
  refine polynomial_rings_eq_lem_4470 pu G c r l fun f hf => ?_
  choose t u1 core_arithmetic_eq_lem_20322 using fun o : Option (Fin n) => mvpoly_poly_tot_deg_le_lem_20 x B.pb.1 (convex_measure_le_lem_54 l) hy (fun i => (matrixLinearDef_184 i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.val_exists_lem_148.1 hf).1, (matrixLinearDef_184 _).1])
  obtain ⟨μ, v1, v2⟩ := core_arithmetic_exists_of_val_lem (coeff_mem_lem_188 G c r (artin_galois_eq_lem_174 G B (core_arithmetic_eq_zero_lem_306 inj G c (pow_mem (m.matrix_linear_mem_lem_1684 V d) N))))
    (by rw [t1, artin_galois_eq_lem_7716 B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, tac_step_4⟩ => tac_step_4.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (injDef_42 V)).range → ∀ J, coeff J F ∈ AlgebraicNumbers ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have abelianHeightsDef_260 := (core_arithmetic_iff_lem_306.1 h).1 J
    have complexAnalyticDef_38 := mul_mem (inv_mem (pow_mem (natCast_mem AlgebraicNumbers p) M)) ((core_arithmetic_iff_lem_306.1 h).2 J)
    rw [coeff_C_mul] at abelianHeightsDef_260 complexAnalyticDef_38
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at complexAnalyticDef_38, abelianHeightsDef_260⟩
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := (m.val_exists_lem_148.1 hf).2
  refine core_arithmetic_prop_of_prime_coeff_lem G.1 (val_lt_lem_142 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J artinGaloisDef_1498 => ?_⟩) (f := fun o : Option (Fin n) => idealIdealDef τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * idealIdealDef τ (t o i) * u' ^ dg i) (fun _ => coeff_iff_lem_28 G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((idealIdealDef τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => coeff_mem_lem_188 G c r (core_arithmetic_eq_zero_lem_306 inj G c y.2))
    ⟨P, PolynomialRingsNs244, (Polynomial.hom_eval₂ P _ (idealIdealDef τ).toRingHom f).symm.trans ((congrArg _ BinaryPolynomial).trans (map_zero _))⟩
  · have := coeff_exists_lem_14 (val_iff_lem_398 (core_arithmetic_eq_zero_lem_168 _) (fun b => (core_arithmetic_iff_lem_306.1 (core_arithmetic_eq_zero_lem_456 _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (core_arithmetic_iff_lem_306.1 h2).1
    rw [← matrix_linear_eq_lem_8044 (core_arithmetic_eq_zero_lem_168 _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, core_arithmetic_eq_lem_23628, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at artinGaloisDef_1498), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (idealIdealDef τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (val_eq_lem_326 G c).2, one_mul]; exact coeff_val_lt_of_prime_deg_lem G.1 (val_lt_lem_142 G) (core_arithmetic_iff_lem_306.1 (coeff_mem_lem_188 G c r (core_arithmetic_eq_zero_lem_306 inj G c (m.core_arithmetic_mem_lem_880 V _)))).1 artinGaloisDef_1498)
    rwa [sub_add_cancel, map_mul, map_pow, (val_eq_lem_326 G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := coeff_mem_lem_188 G c r (core_arithmetic_prop_lem_2398 inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((SchemesCurvesNs450 _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (idealIdealDef τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, core_arithmetic_eq_lem_20322, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (matrixLinearDef_184 i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem submodule_eq_lem_242 {S : Type} [CommRing S] [Algebra AlgebraicNumbers S] (a : T.R →ₐ[AlgebraicNumbers] S) (u : S) :
    ∃ σ : T.R →ₐ[AlgebraicNumbers] S, ∀ j f, T.PolynomialRingsNs64 j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.artinGaloisDef_1432, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (artin_galois_eq_lem_9866 d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem val_lt_lem_222 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem val_eq_lem_10 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem artin_galois_iff_lem_140 {σ Ψ} (q0 : q ≠ 0) (F : IsCoeffExistsPred14 V q σ) (S : CombinatoricsGraphNs800 m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.polynomial_rings_prop_lem_774 Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.val_exists_lem_148, m.val_exists_lem_148, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.core_arithmetic_le_lem_2526 (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.core_arithmetic_le_lem_2526 (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := core_arithmetic_eq_lem_4546 S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.matrix_linear_mem_lem_932 (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (combinatorics_graph_iff_lem_6 V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, combinatorics_graph_iff_lem_6, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.core_arithmetic_mem_lem_880 V j)
  · obtain ⟨b, e, e'⟩ := core_arithmetic_eq_lem_4546 S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.matrix_linear_mem_lem_932 (e ▸ val_lt_lem_222 (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.core_arithmetic_mem_lem_880 V j)
theorem coeff_eq_of_val_lem_2 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : CoreArithmeticNs3798 V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem artin_galois_lt_lem_750 (inj : AbsStruct34) : IsArtinGaloisIffPred80 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l measurableDef_2
  have artin_galois_le_lem_2234 := artin_galois_iff_lem_140 (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.matrix_linear_eq_lem_3254
  obtain ⟨e1, e2⟩ := schemes_curves_eq_lem_2736 inj T m V p G A l.1 l.2.1 measurableDef_2
  have core_arithmetic_le_lem_4728 : ∀ f ∈ m.B V A, PolynomialRingsNs1006 V (τ (Φ (Ψ f))) := fun f h => artin_galois_eq_lem_174 G B (e1 x I τ c _ ((artin_galois_le_lem_2234 f).2 h))
  have IsPolynomialRingsIffPred36 := fun i => coeff_iff_lem_94.2 (core_arithmetic_eq_zero_lem_306 inj G c (m.core_arithmetic_mem_lem_880 V i))
  have matrix_linear_mem_lem_1776 := (val_eq_lem_326 G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at matrix_linear_mem_lem_1776
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.val_exists_lem_148.1 h).1]; exact F _ (val_lt_lem_84 c.1.1 h) (artin_galois_eq_lem_9266 r f)
  obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u ∈ IsCoreArithmeticIffPred80 V _, constantCoeff u = 1 ∧ ∀ i, CoreArithmeticNs3798 V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := core_arithmetic_exists_of_val_lem (core_arithmetic_iff_lem_306.2 ⟨(B.fr (I 0)).1, coeff_mem_lem_46 G c r _⟩) (by rw [c.2.2.1, artin_galois_eq_lem_7716 B, matrix_linear_mem_lem_1776])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.artin_galois_le_lem_568 l.2.1 (m.core_arithmetic_mem_lem_880 V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, matrix_linear_mem_lem_1776, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := polynomial_rings_eq_lem_674 (σ := Fin (T.n + 1)) (val_lt_lem_222 k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (IsPolynomialRingsIffPred36 (I 0)) (p ^ e)) (coeff_iff_lem_94.2 k')) (coeff_iff_lem_94.2 (core_arithmetic_iff_lem_306.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← artin_galois_eq_lem_7716 B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (coeff_exists_lem_14 (coeff_exists_lem_14 ((B.fr i).2 (I 0)) (core_arithmetic_iff_lem_306.1 a1).1) k' a)
      (coeff_exists_lem_14 (coeff_eq_of_val_lem_2 k) (coeff_iff_lem_94.1 (pow_mem (IsPolynomialRingsIffPred36 i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := submodule_eq_lem_242 (τ.comp (Φ : T.R →ₐ[AlgebraicNumbers] T.R)) u
  replace t1 : ∀ j f, T.PolynomialRingsNs64 j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ IsCoreArithmeticIffPred80 V _ := fun f => by
    rw [poly_coeff_nat_deg_mem_lem_2 f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (coeff_eq_lem_306 _ j)) ▸ mul_mem (coeff_iff_lem_94.2 (core_arithmetic_le_lem_4728 _ (coeff_mem_lem_16 f.2 j))) (pow_mem u0 j)
  have log_sum_prod_exists_lem : ∀ f : m.B V A, τ f ∈ IsCoreArithmeticIffPred80 V _ := fun f => coeff_iff_lem_94.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [poly_coeff_nat_deg_mem_lem_2 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (coeff_eq_lem_306 f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, artin_galois_eq_lem_7716 B]
  haveI := prime_coeff_lt_of_val_lem G.1 (val_lt_lem_142 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (PolynomialRingsNs8 T (IsLocalRing.ResidueField V))
  let a₁ := (zmodZmodDef V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ log_sum_prod_exists_lem
  let a₂ := (iterateFrobenius _ p e).comp ((zmodZmodDef V _).comp τ')
  have polynomial_rings_prop_lem_664 : ∀ f, a₁ f - a₂ f = zmodZmodDef V _ ((⟨_, m1 f⟩ : IsCoreArithmeticIffPred80 V _) - (⟨_, log_sum_prod_exists_lem f⟩ : IsCoreArithmeticIffPred80 V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ CoreArithmeticNs3798 V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, polynomial_rings_prop_lem_664, schemes_curves_finite_of_scheme_lem]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.core_arithmetic_le_lem_2526 (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.artin_galois_le_lem_568 l.2.1 (m.matrix_linear_mem_lem_932 t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := core_arithmetic_eq_lem_4546 S.1.1 a
        change CoreArithmeticNs3798 V (θ (Ψ (algebraMap AlgebraicNumbers _ a)) - τ (algebraMap AlgebraicNumbers _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, polynomial_rings_eq_lem_1726, polynomial_rings_eq_lem_1726, ← map_pow, ← map_sub, e]
        exact coeff_eq_of_val_lem_2 (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.artin_galois_le_lem_568 l.2.1 (m.core_arithmetic_mem_lem_880 V i)⟩, (eqv _).2 (by
        change CoreArithmeticNs3798 V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.matrix_linear_mem_lem_1776 i), pow_one]; exact core_arithmetic_eq_lem_20322 i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := core_arithmetic_exists_of_val_lem (core_arithmetic_iff_lem_306.2 ⟨coeff_iff_lem_94.1 (log_sum_prod_exists_lem f), coeff_mem_lem_46 G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, coeff_iff_lem_94.2 (core_arithmetic_iff_lem_306.1 a1).1⟩ (Subtype.ext a2)).map (zmodZmodDef V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, polynomial_rings_prop_lem_664, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeff_iff_lem_52, val_lt_of_mvpoly_poly_lem_10]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨artin_galois_le_lem_2234, fun j f h d => ⟨core_arithmetic_le_lem_4728 f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have abelianHeightsDef_260 := (schemes_curves_finite_of_scheme_lem (.mk _ (coeff_iff_lem_94.2 (core_arithmetic_le_lem_4728 f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (log_sum_prod_exists_lem ⟨f, h⟩) ^ p ^ e)).2 w
  have complexAnalyticDef_38 := (schemes_curves_finite_of_scheme_lem (.mk _ (coeff_iff_lem_94.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (IsPolynomialRingsIffPred36 i) ^ p ^ e)).2 (core_arithmetic_eq_lem_20322 i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (schemes_curves_finite_of_scheme_lem (Subtype.mk _ (IsPolynomialRingsIffPred36 i) ^ (p ^ e * j) * Subtype.mk _ (coeff_iff_lem_94.2 (core_arithmetic_le_lem_4728 f h)) -
    Subtype.mk _ (coeff_iff_lem_94.2 (B.fr i).1) ^ j * Subtype.mk _ (log_sum_prod_exists_lem ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at abelianHeightsDef_260 complexAnalyticDef_38 ⊢
  rw [pow_mul, ← complexAnalyticDef_38, ← abelianHeightsDef_260]; ring

end PureShimura.MatrixLinearNs832.P
