import Proofs.PolynomialRings.PolynomialRingsNs856DerivCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs856
open Matrix MvPolynomial Function Filter Topology
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}

lemma sum_exists_lem_6 {q : K} (h : AlgebraicIndependent ℚ w) (d : ¬ AlgebraicIndependent ℚ fun o : Option (Fin s) => o.elim q w) :
    ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q w) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q w) (pderiv none Q) ≠ 0 := by
  have e : ∀ i : (Finset.univ.erase none : Finset (Option (Fin s))), ∃ a, i.1 = some a := fun i =>
    Option.ne_none_iff_exists'.1 (Finset.ne_of_mem_erase i.2)
  choose g hg using e
  obtain ⟨G, -, b⟩ := OptimalSubvarieties.K.mvpoly_poly_deriv_ne_zero_lem_12 (k := ℚ) (x := fun o : Option (Fin s) => o.elim q w) (I := Finset.univ.erase none) (j := none)
    (by convert h.comp g fun a b c => Subtype.ext (by rw [hg, hg, c]) using 2 with i; rw [hg]; rfl) (by simp)
    fun c => d (c.comp (fun o => ⟨o, by simp⟩) fun a b c => congrArg Subtype.val c)
  exact ⟨G, b⟩
lemma mvpoly_poly_eq_zero_lem_290 {σ : Type} {a : σ → K} {z : K} (h : IsIntegral (Algebra.adjoin ℚ (Set.range a)) z) :
    ∃ Q : Polynomial (MvPolynomial σ ℚ), Q.Monic ∧ Q.eval₂ (aeval a : _ →ₐ[ℚ] K) z = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, m, e⟩ := h
  obtain ⟨Q, rfl, -, m'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ((aeval a).rangeRestrict : _ →ₐ[ℚ] _).toRingHom)
    (Polynomial.map_surjective _ (aeval a).rangeRestrict_surjective P) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨Q, m', e⟩
variable (δ L₀ n) in
structure ConvexMeasureSitesNs2 (R : Set K) (x x₁ : Fin s → K) : Prop where
  sg : ∀ q ∈ CoreArithmeticNs428 δ L₀ n, q ∉ R → q⁻¹ ∈ R
  m : ∀ a, x a ∈ CoreArithmeticNs428 δ L₀ n ∧ x₁ a ∈ L₀ ∧ x₁ a ∈ R
  IsMatrixLinearLePred76 : ∀ x' : Fin s → K, (∀ a, x' a ∈ CoreArithmeticNs428 δ L₀ n ∧ x' a ∈ R) → derivCoeffNatDegDef δ x' / derivCoeffNatDegDef δ x ∈ R
lemma artin_galois_eq_of_prime_lem_122 (j : K →+* ℂ) {y : L → ℂ} (h : y ∈ IsArtinGaloisLtPred22 fun a : L => j a) : ArtinGaloisNs1088 y := fun P e =>
  mvpoly_poly_ne_zero_lem_190 h P ((OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_supp_le_lem_98 j.toRatAlgHom _ P).trans (by rw [e, map_zero]))
lemma mvpoly_poly_eq_lem_1336 (j : K →+* ℂ) {a : K} (m : a ∈ PolynomialRingsNs1660 L) : ev (fun a : L => j a) a = j a :=
  (OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_supp_le_lem_98 j.toRatAlgHom _ _).trans (congrArg j (matrix_linear_mem_lem_668 m))
lemma witt_subspace_eq_lem_746 (y : L → ℂ) (a : K) : eval y (MvPolynomial.map (algebraMap ℚ ℂ) (matrix_linear_eq_of_mvpoly_poly_lem_274 L a)) = ev y a := eval_map _ _ _

variable [Fintype L] {κ ι : Type} [Fintype κ] [Fintype ι] (j : K →+* ℂ) (π : κ → L) {I : Fin s → κ} {J : ι → κ}
lemma diff_prop_of_deriv_lem_2 (sec : IsMatrixEventuallyPred2) (S : AbelianHeightsNs16 δ L₀ fun a => π (I a)) {m i e k : ℕ} (hL : CoreArithmeticNs428 δ L₀ (k * i + 1) ⊆ L) (p0 : ∀ c, (π c).1 ∈ L₀)
    (bas : PolynomialRingsNs852 (fun a : L => j a) (π ∘ I)) {h : MvPolynomial κ ℂ} {Ξ : (LinearRecurrenceNs138 s → κ → ℂ) → LinearRecurrenceNs138 s → ℂ} {C : ℝ} {η : κ → ℂ}
    (hη : η = (fun a : L => j a) ∘ π) (h0 : eval η h ≠ 0)
    (H : ∀ β w, CoreArithmeticStepNs2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → MatrixLinearNs84 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e)
    (H0 : ∀ β, CoreArithmeticStepNs2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0) :
    ∃ (g : MvPolynomial L ℂ) (f : (L → ℂ) → ℂ), eval (fun a : L => j a) g ≠ 0 ∧
      (∀ b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers fun a : L => j a, ∃ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0) ∧
      ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ IsArtinGaloisLtPred22 (fun a : L => j a) → f y' = F y') ∧
        ∃ x, Top δ L₀ (polynomial_rings_eq_lem_2610 y) (k * i) x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ polynomial_rings_eq_lem_2610 y (x₁ a) ≤ B) →
          ‖f y‖ * polynomial_rings_eq_lem_2610 y (π (J c)) ^ k * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x₁) ^ (3 ^ i * e) ≤
            |C| ^ k * B ^ (2 * s * (3 ^ i * e)) * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x) ^ (m * k + 3 ^ i * e) := by
  subst hη
  obtain ⟨g, matrixLinearDef_936, hg⟩ := sec s L _ _ bas
  choose! β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using hg
  have matrix_linear_eq_lem_4104 : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → β y (y ∘ π ∘ I) = y := fun y a b => ((polynomial_rings_eq_lem_4406 y a b).self_of_nhds a).symm
  have sp : ∀ q : L, ∃ Q : MvPolynomial (Option (Fin s)) ℚ, aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) Q = 0 ∧
      aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1) (pderiv none Q) ≠ 0 := fun q =>
    sum_exists_lem_6 (bas.1.of_comp j.toRatAlgHom) fun c => (AlgebraicIndependent.option_iff.1 (by
      convert c.map' (f := j.toRatAlgHom) j.injective using 2 with o; cases o <;> rfl)).2 (bas.2 q)
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using sp
  have matrix_linear_ne_zero_lem_334 := fun q : L => polynomial_rings_mem_of_mvpoly_poly_lem_210 (L := L) (u := fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (Option.rec (mvpoly_poly_eq_lem_1820 q.2) fun a => mvpoly_poly_eq_lem_1820 (π (I a)).2) (pderiv none (Q q))
  have artinGaloisDef_324 : ∀ y : L → ℂ, AnalyticAt ℂ (fun y : L → ℂ => y ∘ π ∘ I) y := fun y =>
    analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.1 analyticAt_id _
  have ce : ∀ (P : MvPolynomial L ℂ) y, eval y P ≠ 0 → ∀ᶠ y' in 𝓝 y, eval y' P ≠ 0 := fun P y =>
    (continuous_eval P).continuousAt.eventually_ne
  have loc : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → eval y (rename π h) ≠ 0 → ∀ᶠ y' in 𝓝 y, y' ∈ IsArtinGaloisLtPred22 (fun a : L => j a) →
      Ξ (fun z => β y' z ∘ π) (y' ∘ π ∘ I) = Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) := fun y a b c => by
    filter_upwards [ce _ y b, ce _ y c, polynomial_rings_eq_lem_4406 y a b, (artinGaloisDef_324 y).continuousAt.eventually (mvpoly_poly_eq_lem_1986 y a b).ev] with y' b' c' d1 d2 a'
    rw [eval_rename] at c'
    exact (H _ _ (d2.comp π) (by rwa [← d1 a'])).1 _ ((d2.matrix_linear_eq_of_mvpoly_poly_lem_8 (by rw [← d1 a']; exact polynomial_rings_eq_lem_4406 y' a' b')).fun_comp (· ∘ π))
  refine ⟨g * rename π h * ∏ q, MvPolynomial.map (algebraMap ℚ ℂ) (matrix_linear_eq_of_mvpoly_poly_lem_274 L (aeval (fun o : Option _ => o.elim q.1 fun a => (π (I a)).1)
    (pderiv none (Q q)))), fun y => Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I) ^ k, ?_, fun b hb => ?_, fun y hy g1 => ?_⟩
  · simp only [map_mul, map_prod, witt_subspace_eq_lem_746, eval_rename, mvpoly_poly_eq_lem_1336 j (matrix_linear_ne_zero_lem_334 _)]
    exact mul_ne_zero (mul_ne_zero matrixLinearDef_936 h0) (Finset.prod_ne_zero_iff.2 fun q _ => (map_ne_zero j).2 (core_arithmetic_exists_lem_182 q))
  · have s1 := mvpoly_poly_eq_lem_1986 _ artin_galois_eq_lem_7946 matrixLinearDef_936
    have e0 := matrix_linear_eq_lem_4104 _ artin_galois_eq_lem_7946 matrixLinearDef_936
    have t := s1.1.continuousAt.tendsto
    rw [e0] at t
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := ((not_eventually.1 fun c => hb (polynomial_rings_eq_lem_3516 _ artin_galois_eq_lem_7946 matrixLinearDef_936 b c)).and_eventually (s1.2.and
      ((t.eventually (loc _ artin_galois_eq_lem_7946 matrixLinearDef_936 (by rwa [eval_rename]))).and ((H _ _ (s1.comp π) (by rwa [e0])).2.1.continuousAt.eventually_ne
        (H0 _ (s1.comp π) (congrArg (· ∘ π) e0)))))).exists
    refine ⟨_, matrix_linear_ne_zero_lem_38.1, matrix_linear_mem_lem_1776, pow_ne_zero _ ?_⟩
    rwa [matrix_linear_mem_lem_616 matrix_linear_ne_zero_lem_38.1, matrix_linear_ne_zero_lem_38.2]
  simp only [map_mul, map_prod, witt_subspace_eq_lem_746, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at g1
  obtain ⟨⟨g1, g2⟩, coreArithmeticDef_2204⟩ := g1
  have s1 := mvpoly_poly_eq_lem_1986 y hy g1
  have e0 := matrix_linear_eq_lem_4104 y hy g1
  obtain ⟨-, matrix_linear_eq_lem_6810, IsMvpolyPolyCardExistsPred10⟩ := H _ _ (s1.comp π) (by rwa [e0, ← eval_rename])
  refine ⟨⟨fun y' => Ξ (fun z => β y z ∘ π) (y' ∘ π ∘ I) ^ k, (matrix_linear_eq_lem_6810.comp_of_eq (artinGaloisDef_324 y) rfl).pow k,
    (loc y hy g1 g2).mono fun y' a b => congrArg (· ^ k) (a b)⟩, ?_⟩
  have G : ArtinGaloisNs636 δ L₀ (β y) (y ∘ π ∘ I) (k * i) := by
    have artin_galois_eq_lem_10278 : ∀ a, ev y a ≠ 0 → ∀ᶠ z in 𝓝 (y ∘ π ∘ I), ev (β y z) a ≠ 0 := fun a n =>
      (mvpoly_poly_cont_eq_lem_6 s1.1 a).continuousAt.eventually_ne (show ev (β y (y ∘ π ∘ I)) a ≠ 0 by rw [e0]; exact n)
    filter_upwards [s1.ev, eventually_all.2 fun q => artin_galois_eq_lem_10278 _ (coreArithmeticDef_2204 q (Finset.mem_univ q))] with z a b
    exact ⟨a.1, artin_galois_eq_of_prime_lem_122 j a.2.self_of_nhds.1, fun q hq => S.deriv_sum_eq_of_coeff_lem hL a.1 (a.2.mono fun z c => ⟨artin_galois_eq_of_prime_lem_122 j c.1, fun a =>
      ((artin_galois_eq_of_prime_lem_122 j c.1).val (π (I a))).trans (congrFun c.2 a)⟩) hq (witt_subspace_eq_lem_336 ⟨q, hL (.inl hq)⟩) (b ⟨q, hL (.inl hq)⟩)⟩
  have V := (artin_galois_eq_of_prime_lem_122 j hy).polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
  obtain ⟨x, t⟩ := S.top V fun a c => mvpoly_poly_eq_lem_1820 (hL c)
  obtain ⟨x₀, t₀⟩ := S.top V (n := 0) fun a c => mvpoly_poly_eq_lem_1820 (hL (mono (by omega) c))
  refine ⟨x, t, fun c x₁ B WittSubspaceNs1172 hB => ?_⟩
  have b := S.bound hL G (T := ‖Ξ (fun z => β y z ∘ π) (y ∘ π ∘ I)‖ * polynomial_rings_eq_lem_2610 y (π (J c))) (m := m) (i := i) (e := e)
    (mul_nonneg (norm_nonneg _) (V.nn _)) (abs_nonneg C) (fun A x a x1 matrix_linear_eq_lem_8048 => by
      have := IsMvpolyPolyCardExistsPred10 A x a x1 (fun c c1 => (matrix_linear_eq_lem_8048 _ (p0 c) ((congrArg norm (G.self_of_nhds.2.1.val (π c))).trans_le c1)).congr
        (G.mono fun z d => d.2.1.val _)) c
      rw [norm_mul, norm_mul, norm_pow, mul_assoc, e0, Function.comp_apply, ← (artin_galois_eq_of_prime_lem_122 j hy).val] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (x₀ := x₀) (x' := x) (by rw [e0]; exact t₀)
    (by rw [e0]; exact t) k le_rfl x (by rw [e0]; exact t)
  rw [e0] at b
  have d := pow_le_pow_left₀ (V.nn _) ((t₀.2 x₁ fun a => (hB a).1).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (g := fun _ => B ^ 2) (fun a _ => by positivity) fun a _ => pow_le_pow_left₀ (by positivity) (max_le WittSubspaceNs1172 (hB a).2) 2) (V.nn _))) (3 ^ i * e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc] at d
  rw [norm_pow, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left d (pow_nonneg (mul_nonneg (norm_nonneg _) (V.nn _)) k)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

lemma polynomial_rings_eq_of_inj_lem_26 (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyIdealStruct98) (ib : MvpolyPolyIdealStruct8) (core_arithmetic_eq_lem_10620 : IsTotDegExistsPred4) (S : AbelianHeightsNs16 δ L₀ w) (hL : CoreArithmeticNs428 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (matrixLinearDef_936 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers fun a : L => j a, ∃ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ IsArtinGaloisLtPred22 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (polynomial_rings_eq_lem_2610 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ polynomial_rings_eq_lem_2610 y (x₁ a) ≤ B) →
        ‖f y‖ * polynomial_rings_eq_lem_2610 y (u c) ^ k * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x₁) ^ e ≤ C * B ^ e' * polynomial_rings_eq_lem_2610 y (derivCoeffNatDegDef δ x) ^ a) :
    ∃ (z : K) (r : ℕ), z ≠ 0 ∧ 0 < r ∧ ∀ (R : Set L) (x x₁ : Fin s → L) c, ConvexMeasureSitesNs2 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) →
      ∃ Q : Polynomial (MvPolynomial R ℚ), Q.Monic ∧ Q.eval₂ (aeval fun r : R => r.1.1 : _ →ₐ[ℚ] K)
        (z * (u c ^ k * derivCoeffNatDegDef δ (x₁ ·) ^ e * (derivCoeffNatDegDef δ (x ·))⁻¹ ^ a) ^ r) = 0 := by
  classical
  have pr := (p1 L AlgebraicNumbers fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ CoreArithmeticNs428 δ L₀ (n + 1), q ∈ PolynomialRingsNs1660 L := fun q c => mvpoly_poly_eq_lem_1820 (hL c)
  have le : ∀ y ∈ IsArtinGaloisLtPred22 fun a : L => j a, ∀ q ∈ L, polynomial_rings_eq_lem_2610 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((artin_galois_eq_of_prime_lem_122 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨A, b, matrix_linear_eq_lem_4104, hb⟩ := mvpoly_poly_tot_deg_exists_lem_18 L _ g f (e' + a) C pr (matrix_linear_eventually_of_mvpoly_poly_lem_4 artin_galois_eq_lem_7946 matrixLinearDef_936) fun y hy g1 => ⟨by
    obtain ⟨x, t, IsMvpolyPolyCardExistsPred10⟩ := (H y hy g1).2
    have V := (artin_galois_eq_of_prime_lem_122 j hy).polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
    have := IsMvpolyPolyCardExistsPred10 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.mvpoly_poly_eq_lem, show polynomial_rings_eq_lem_2610 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.ideal_prime_eq_zero_lem_2 fun a => (t.1 a).1))) a)
      (by positivity)), (H y hy g1).1⟩
  let τ := {t : Set L × (Fin s → L) × (Fin s → L) × ι // ConvexMeasureSitesNs2 δ L₀ n (Subtype.val '' t.1) (t.2.1 ·) (t.2.2.1 ·)}
  let G : τ → K := fun t => u t.1.2.2.2 ^ k * derivCoeffNatDegDef δ (t.1.2.2.1 ·) ^ e * (derivCoeffNatDegDef δ (t.1.2.1 ·))⁻¹ ^ a
  have m1 := fun t : τ => r1 _ (S.ideal_prime_eq_zero_lem_2 fun a => mono n.zero_le (t.2.m a).2.1)
  have log_sum_prod_exists_lem := fun t : τ => S.ideal_prime_eq_zero_lem_2 fun a => (t.2.m a).1
  have abelian_heights_eq_lem_2914 := fun t : τ => r1 _ (S.inv' _ _ (log_sum_prod_exists_lem t))
  have val_fld_1812 := fun t : τ => mul_mem (pow_mem (mvpoly_poly_eq_lem_1820 (u t.1.2.2.2).2) k) (pow_mem (m1 t) e)
  obtain ⟨z, matrix_linear_mem_lem_1776, z0, r, abelianHeightsDef_526, hz⟩ := core_arithmetic_eq_lem_10620 L τ (fun a => j a) A b (fun t => matrix_linear_eq_of_mvpoly_poly_lem_274 L (G t)) (fun t => t.1.1) (by
    obtain ⟨y, hy, mvpoly_poly_eq_lem_1986, f1⟩ := nz b matrix_linear_eq_lem_4104
    exact matrix_linear_eventually_of_mvpoly_poly_lem_4 hy fun c => f1 (by rw [(hb y hy mvpoly_poly_eq_lem_1986).2, c, zero_div])) matrix_linear_eq_lem_4104 fun t => by
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ib L _ (A * MvPolynomial.map (algebraMap ℚ ℂ) (matrix_linear_eq_of_mvpoly_poly_lem_274 L (G t))) b t.1.1 pr matrix_linear_eq_lem_4104 fun B =>
        ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy mvpoly_poly_eq_lem_1986 hB => by
          obtain ⟨x, core_arithmetic_eq_lem_9912, IsMvpolyPolyCardExistsPred10⟩ := (H y hy (hb y hy mvpoly_poly_eq_lem_1986).1).2
          have V := (artin_galois_eq_of_prime_lem_122 j hy).polynomial_rings_eq_lem_1228 (NormedField.toAbsoluteValue ℂ)
          have hB' : ∀ q ∈ Subtype.val '' t.1.1, polynomial_rings_eq_lem_2610 y q ≤ max 1 B := by
            rintro _ ⟨q, hq, rfl⟩
            exact (congrArg norm ((artin_galois_eq_of_prime_lem_122 j hy).val q)).trans_le ((hB q hq).trans (le_max_right _ _))
          obtain ⟨f1, f2⟩ := S.prod_mem_lem_56 V r1 (fun a => x a ∉ Subtype.val '' t.1.1) fun a => (core_arithmetic_eq_lem_9912.1 a).1
          have linear_recurrence_eq_lem_228 := hB' _ (t.2.IsMatrixLinearLePred76 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, t.2.sg _ (core_arithmetic_eq_lem_9912.1 a).1 c]⟩)
          rw [div_eq_mul_inv, show polynomial_rings_eq_lem_2610 y _ = _ from V.mul _ (r1 _ (S.ideal_prime_eq_zero_lem_2 f1)) _ (abelian_heights_eq_lem_2914 t)] at linear_recurrence_eq_lem_228
          have linear_recurrence_eq_lem_836 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
            (fun a _ => by split_ifs <;> positivity) fun a _ => by
              split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (core_arithmetic_eq_lem_9912.1 a).2]))) (V.nn _)).trans linear_recurrence_eq_lem_228
          rw [map_mul, witt_subspace_eq_lem_746, mul_div_right_comm, ← (hb y hy mvpoly_poly_eq_lem_1986).2, norm_mul, show ‖ev y (G t)‖ = _ from
            V.mul _ (val_fld_1812 t) _ (pow_mem (abelian_heights_eq_lem_2914 t) a), V.mul _ (pow_mem (mvpoly_poly_eq_lem_1820 (u _).2) k) _ (pow_mem (m1 t) e), V.pow (mvpoly_poly_eq_lem_1820 (u _).2),
            V.pow (m1 t), V.pow (abelian_heights_eq_lem_2914 t), ← mul_assoc, ← mul_assoc]
          refine (mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 _ _ _ (le_max_left 1 B) fun a => ⟨(t.2.m a).2.1, hB' _ (t.2.m a).2.2⟩)
            (pow_nonneg (V.nn _) a)).trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (V.nn _)) linear_recurrence_eq_lem_836 a) (by positivity)⟩
      exact ⟨Q, witt_subspace_eq_lem_336, fun y hy mvpoly_poly_eq_lem_1986 => by have := core_arithmetic_exists_lem_182 y hy mvpoly_poly_eq_lem_1986; rwa [map_mul, witt_subspace_eq_lem_746] at this⟩
  obtain ⟨z, rfl⟩ : z ∈ j.fieldRange := (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)) matrix_linear_mem_lem_1776
  refine ⟨z, r, fun c => z0 (by rw [c, map_zero]), abelianHeightsDef_526, fun R x x₁ c o => ?_⟩
  have := hz ⟨(R, x, x₁, c), o⟩
  rw [Set.image_eq_range] at this
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_eq_zero_lem_290 this
  refine ⟨Q, witt_subspace_eq_lem_336, j.injective ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, map_mul, map_pow, ← core_arithmetic_exists_lem_182]
  congr 1
  exacts [RingHom.ext fun P => (OptimalSubvarieties.MatrixLinearNs1842.mvpoly_poly_supp_le_lem_98 j.toRatAlgHom _ P).symm,
    congrArg (j z * · ^ r) (mvpoly_poly_eq_lem_1336 j (mul_mem (val_fld_1812 ⟨(R, x, x₁, c), o⟩) (pow_mem (abelian_heights_eq_lem_2914 ⟨(R, x, x₁, c), o⟩) a))).symm]

end PureShimura.Z.PolynomialRingsNs856
