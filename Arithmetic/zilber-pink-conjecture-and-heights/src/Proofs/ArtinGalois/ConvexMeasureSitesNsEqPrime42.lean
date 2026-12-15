import Proofs.PolynomialRings.ConvexMeasureSitesNsEq110

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806 IntermediateField Module NumberField
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {M : ℕ} {D : PolynomialRingsNs280}

theorem val_eq_of_prime_lem_42 (O : ValuationSubring ℂ) {p N : ℕ} (h : p.Coprime N) (v : O.valuation (p : ℂ) < 1) : O.valuation (N : ℂ) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_or_lt.resolve_right fun w => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (u : ℂ), O.valuation u < 1 → O.valuation (a * u) < 1 := fun a u s => (map_mul _ _ _).trans_lt
    ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O a))).trans_lt s)
  refine (O.valuation.map_add_lt (k a _ v) (k b _ w)).ne ?_
  rw [show (a : ℂ) * p + b * N = 1 by exact_mod_cast e, map_one]
theorem abelian_heights_eq_lem_8 (D : PolynomialRingsNs280) (M0 : 0 < M) : ∃ Δ : Finset (matrixLinearDef_768 D.n), ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ ∈ Δ, δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ γ * δ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : CoreArithmeticNs1920 D.n (ZMod M)) (h : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨(Set.finite_range r).toFinset, fun γ g => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, r1 _ ⟨γ, g, rfl⟩,
    (core_arithmetic_iff_lem_334 g (r1 _ ⟨γ, g, rfl⟩)).2 (matrix_norm_iff_of_prime_lem.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem artin_galois_eq_lem_8524 (C : D.LinearRecurrenceNs6) {a : ℕ} {𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ} (L : ConvexMeasureCellNs8 M 𝒜) {γ x} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : x ∈ D.X) (c₀) :
    IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) = IsConvexMeasureLePred C M 𝒜 c₀ x := by
  funext j
  rcases j with j | ⟨i, s, t⟩
  · exact core_arithmetic_eq_lem_20128 (core_arithmetic_prop_lem_226 (C.base M L.1 (primeCardDef L)).1 g m) c₀ j
  obtain ⟨δ, d, e⟩ := L.2.2 i γ g
  have := core_arithmetic_eq_lem_20128 (core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) d (core_arithmetic_mem_lem_602 (L.2.1.choose_spec.2 i).1.1 m)) s t
  rw [← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, ← e, submodule_eq_lem_418, core_arithmetic_mem_lem_614] at this
  exact this
theorem artin_galois_iff_lem_848 (σ : ℂ ≃+* ℂ) : ∃ F : AlgClosureLoc10, ∀ a, a ∈ F ↔ σ a = a :=
  ⟨(RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q, fun _ => Iff.rfl⟩
theorem abelian_heights_le_lem_14 (A : ℝ) (B e : ℕ) : ∃ c : ℕ, ∀ (d d' : ℕ) (l R : ℝ), 0 ≤ A → 0 ≤ R → 0 < d' → d' ≤ d * B → l ≤ d' ^ e * (R + A) →
    l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A + B + 1) one_lt_two
  refine ⟨(m + 1) * e + (m + 1) + 1, fun d d' l R PolynomialRingsNs498 MatrixLinearNs1918 d0 h h' => ?_⟩
  have d1 : (1 : ℝ) ≤ d' := Nat.one_le_cast.2 d0
  have h1 : (d' : ℝ) ≤ d * B := by exact_mod_cast h
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = d + 2 := ⟨_, rfl⟩
  have WittSubspaceNs1126 : 2 ≤ Y := hY ▸ le_add_of_nonneg_left d.cast_nonneg
  have h2 := hm.le.trans (pow_le_pow_left₀ zero_le_two WittSubspaceNs1126 m)
  have h3 : (d' : ℝ) ≤ Y ^ (m + 1) := h1.trans ((mul_le_mul (by linarith) (by linarith) constantZero (by linarith)).trans (pow_succ' Y m).ge)
  have h4 : A + 1 ≤ Y ^ (m + 1) := by rw [pow_succ]; nlinarith
  have h5 := pow_le_pow_left₀ (by linarith) h3 e
  have core_arithmetic_eq_lem_23628 : 1 ≤ (Y ^ (m + 1)) ^ e := one_le_pow₀ (by linarith)
  rw [← hY, pow_succ, pow_add, pow_mul]
  generalize (Y ^ (m + 1)) ^ e = U at h5 core_arithmetic_eq_lem_23628
  generalize Y ^ (m + 1) = V at h3 h4
  have h7 : l ≤ U * (V * (R + 1)) := h'.trans (mul_le_mul h5 (by nlinarith) (by linarith) (by linarith))
  have h_dvd_hyp_98 : V ≤ V * (R + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_eq_hyp_32 : V * (R + 1) ≤ U * (V * (R + 1)) := le_mul_of_one_le_left (by linarith) core_arithmetic_eq_lem_23628
  have h_step_hyp_48100 : l / d' ≤ U * (V * (R + 1)) := (div_le_div_of_nonneg_right h7 (by linarith)).trans (div_le_self (by linarith) d1)
  have := mul_le_mul_of_nonneg_right WittSubspaceNs1126 (show 0 ≤ U * (V * (R + 1)) by linarith)
  linarith

theorem polynomial_rings_eq_zero_of_inj_lem_4 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (artin_galois_exists_lem_598 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (r2 : IsDiscrPrimeValExistsPred2) (ga : CoreArithmeticNs4000) (fr : IsPrimeValLtPred) : IsPolyValExistsPred2 := by
  intro D C M a 𝒜 L
  classical
  have LinearRecurrenceNs110 := primeCardDef L
  obtain ⟨N, MatrixLinearNs996, hN⟩ := fr D C M L.1 LinearRecurrenceNs110
  obtain ⟨Δ, hΔ⟩ := abelian_heights_eq_lem_8 D L.1
  obtain ⟨e, he⟩ := artin_galois_exists_lem_598
  haveI := adjoin.finiteDimensional (C.base M L.1 LinearRecurrenceNs110).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  have CoreArithmeticNs2152 := mul_ne_zero MatrixLinearNs996.ne' (Int.natAbs_ne_zero.2 (discr_ne_zero ℚ⟮C.ζ M⟯))
  refine (abelian_heights_le_lem_14 (∑ p ∈ (N * (discr ℚ⟮C.ζ M⟯).natAbs).primeFactors, Real.log p) (finrank ℚ ℚ⟮C.ζ M⟯ * Δ.card) e).imp
    fun c hc y k _ R I sum_mem_of_ideal_lem_10 x m p c₀ => ?_
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → σ (C.ζ M) = C.ζ M → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (IsConvexMeasureLePred C M 𝒜 c₀ x j) = IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s IsMatrixLinearExistsPred624 => by
    obtain ⟨γ, g, u, a1, a2⟩ := core_arithmetic_eq_zero_lem_426 C L.1 LinearRecurrenceNs110 (s _ I.2.2.1) IsMatrixLinearExistsPred624 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_20128 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L (s _ I.2.2.1) IsMatrixLinearExistsPred624 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ ℚ⟮C.ζ M⟯) _ (IsConvexMeasureLePred C M 𝒜 c₀ x) (Δ.image fun δ => IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w))
      (s _ (le_sup_right (a := k) (mem_adjoin_simple_self ℚ _)))
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← artin_galois_eq_lem_8524 C L d3 (polynomial_rings_mem_lem_224 d2 m), ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]
  obtain ⟨K, _, -, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (IsConvexMeasureLePred C M 𝒜 c₀ x)) ≤ K := adjoin_le_iff.2 (Set.range_subset_iff.2 K2)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI sum_exists_of_lin_indep_lem : NumberField (adjoin ℚ (Set.range (IsConvexMeasureLePred C M 𝒜 c₀ x))) := {}
  have matrixLinearDef_900 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, sum_exists_of_lin_indep_lem, fun j => subset_adjoin _ _ ⟨j, rfl⟩, hc _ _ _ R (Finset.sum_nonneg fun q _ => matrixLinearDef_900 q)
    (Finset.sum_empty.ge.trans (sum_mem_of_ideal_lem_10 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans (mul_assoc _ _ _).le))) ((he _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ ArtinGaloisNs2700 C y O]
  refine add_le_add (sum_mem_of_ideal_lem_10 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q h => ?_) fun q _ _ => matrixLinearDef_900 q)
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, CoreArithmeticNs2152⟩
  obtain ⟨O, σ, v, polynomial_rings_eq_lem_5384, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_ne_zero_lem_412 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v polynomial_rings_eq_lem_5384 ⟨b, w, z⟩)))
    (by_contra fun z => nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v polynomial_rings_eq_lem_5384 ⟨_, mem_adjoin_simple_self ℚ _, z⟩)).mul_left N))
  obtain ⟨s, s1, s2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M L.1 LinearRecurrenceNs110).1.model.ne x m)
  obtain ⟨K', _, -, -, PolynomialRingsNs1298⟩ := fin s
  have polynomialRingsDef_390 := hN x m γ g O s (val_eq_of_prime_lem_42 O (qp.coprime_iff_not_dvd.2 fun z => nd (z.mul_right _)) v)
    (fun ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => h' (.inr ⟨O, v, t, by simpa only [core_arithmetic_eq_lem_20128 p] using t1, (core_arithmetic_ne_zero_lem_678 p t).1 t2,
      by simpa only [core_arithmetic_eq_lem_20128 p] using matrix_linear_le_lem_2088⟩)) s1 ((artin_galois_eq_zero_lem_948 j s).2 s1) fun i => ⟨s2 i, by
        rw [← artin_galois_exists_lem_230 j]
        exact polynomial_rings_eq_lem_5384 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, PolynomialRingsNs1298 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := artin_galois_iff_lem_848 σ
  exact polynomial_rings_eq_lem_4406 ((hF b).1 (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (artin_galois_eq_lem_8524 C L polynomialRingsDef_390 m c₀) i))) mvpoly_poly_eq_lem_1986))

end PureShimura.Z.ConvexMeasureSitesNs
