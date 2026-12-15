import Proofs.PolynomialRings.ZAbsSumEq
import Proofs.ArtinGalois.ConvexMeasureSitesNsEqPrime42
import Proofs.MatrixLinear.ArtinGaloisNs1388ZmodPrime34

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806 IntermediateField Module NumberField
open PureShimuraBounds (A PolynomialRingsNs410)
open PureShimuraBounds.Z (core_arithmetic_le_lem_4240 mono_eq_lem_66 tensorPower polyDef_8 matrix_linear_le_lem_576)

theorem card_exists_lem_38 (D : PolynomialRingsNs280) {M : ℕ} (M0 : 0 < M) : ∃ Δ : Finset (matrixLinearDef_768 D.n), Δ.card ≤ (M ^ D.n) ^ D.n ∧
    ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ ∈ Δ, δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ γ * δ⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  classical
  haveI : NeZero M := ⟨M0.ne'⟩
  choose! r r1 r2 using fun (t : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, γ.1.map (Int.castRingHom (ZMod M)) = t) => h
  exact ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp), fun γ g => ⟨_, Finset.mem_image_of_mem r (Finset.mem_univ _),
    r1 _ ⟨γ, g, rfl⟩, (core_arithmetic_iff_lem_334 g (r1 _ ⟨γ, g, rfl⟩)).2 (matrix_norm_iff_of_prime_lem.2 (r2 _ ⟨γ, g, rfl⟩).symm)⟩⟩
theorem polynomial_rings_le_lem_1454 {d d' Y c : ℕ} {l R : ℝ} (MatrixLinearNs1918 : 0 ≤ R) (d0 : 0 < d') (h : d' ≤ d * Y) (h' : l ≤ d' ^ 2 * (R + Y))
    (e : Y + 1 + Y ≤ c) : l / d' + d' ≤ (d + 2) ^ c * (R + 1) := by
  have t : Y + 1 ≤ (d + 2) ^ Y := Nat.lt_pow_self (by omega)
  have k : (d' * (Y + 1) : ℝ) ≤ (d + 2) ^ c := by
    exact_mod_cast (Nat.mul_le_mul (h.trans (Nat.mul_le_mul (d.le_add_right 2) (Y.le_succ.trans t))) t).trans
      (by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) e)
  have u : l / d' ≤ d' * (R + Y) := (div_le_iff₀' (Nat.cast_pos.2 d0)).2 (h'.trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_right k (show 0 ≤ R + 1 by linarith), mul_nonneg (mul_nonneg d'.cast_nonneg Y.cast_nonneg) MatrixLinearNs1918]

theorem artin_galois_eq_lem_10372 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (r2 : IsDiscrPrimeValExistsPred2) (ga : CoreArithmeticNs4000) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (fr : PureShimuraBounds.Z.IsValNeZeroPred6) : PureShimuraBounds.Z.IsFinrankExistsPred102 := by
  intro D C b M a 𝒜 B CoreArithmeticNs1946 y k _ R I sum_mem_of_ideal_lem_10 x m p c₀
  classical
  have L := CoreArithmeticNs1946.lv.1
  have LinearRecurrenceNs110 := primeCardDef L
  have hN := fr D C b M a 𝒜 B CoreArithmeticNs1946
  obtain ⟨Δ, h_cont_hyp_28, hΔ⟩ := card_exists_lem_38 D L.1
  obtain ⟨E, _, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), (∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ E) ∧
      finrank ℚ E ≤ A 1 b ∧ |discr E| ≤ A 1 b := by
    obtain ⟨-, -, ζ, -, i, e, -, h⟩ := fl b {z | PolynomialRingsNs410 b z} B fun _ => id
    haveI : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | PolynomialRingsNs410 b z}) := e ▸ adjoin.finiteDimensional i.tower_top
    haveI sum_exists_of_lin_indep_lem : NumberField (adjoin ℚ {z : ℂ | PolynomialRingsNs410 b z}) := {}
    exact ⟨_, sum_exists_of_lin_indep_lem, fun z m => subset_adjoin _ _ m, h⟩
  have CoreArithmeticNs2152 := mul_ne_zero (A 30 b).factorial_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
  have CoreArithmeticNs1616 : (A 30 b).factorial * (discr E).natAbs ≤ A 31 b := (Nat.mul_le_mul (Nat.factorial_le_pow _)
    (le_trans (by rw [Int.abs_eq_natAbs] at matrix_linear_eq_lem_9940; exact_mod_cast matrix_linear_eq_lem_9940) (core_arithmetic_le_lem_4240 (by omega) b))).trans
      (((pow_succ _ _).ge.trans (tensorPower (by omega) (by omega))).trans_eq (mono_eq_lem_66 1 30 b))
  have sz := CoreArithmeticNs1946.sz.1
  have CoreArithmeticNs3740 : finrank ℚ E * Δ.card ≤ A 31 b := ((Nat.mul_le_mul (e2.trans (matrix_linear_le_lem_576 1 _)) (h_cont_hyp_28.trans (tensorPower (b := A 1 b)
    ((tensorPower (by omega) (by omega)).trans (Nat.le_add_right _ _)) (by have := matrix_linear_le_lem_576 1 b; omega)))).trans
      ((pow_two _).ge.trans (tensorPower (Nat.le_add_right _ 3) (by omega)))).trans (by rw [mono_eq_lem_66, mono_eq_lem_66]; exact core_arithmetic_le_lem_4240 (by omega) b)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k, σ b = b) → (∀ b ∈ E, σ b = b) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (IsConvexMeasureLePred C M 𝒜 c₀ x j) = IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s z => by
    have IsMatrixLinearExistsPred624 := z _ (e1 _ CoreArithmeticNs1946.sz.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := core_arithmetic_eq_zero_lem_426 C L.1 LinearRecurrenceNs110 (s _ I.2.2.1) IsMatrixLinearExistsPred624 m n1 fun i =>
      s _ (Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_20128 p c₁ i) (I.2.2.2 i c₁))
    exact ⟨γ, g, (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L (s _ I.2.2.1) IsMatrixLinearExistsPred624 a1 a2⟩
  have fin := fun c₀ => f1 (k ⊔ E) _ (IsConvexMeasureLePred C M 𝒜 c₀ x) (Δ.image fun δ => IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction δ x)) fun σ s => by
    obtain ⟨γ, g, -, h⟩ := key σ (fun b w => s b (le_sup_left (a := k) w)) fun b w => s b (le_sup_right (a := k) w)
    obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
    refine Finset.mem_image.2 ⟨δ, d1, ?_⟩
    rw [funext (h c₀), ← artin_galois_eq_lem_8524 C L d3 (polynomial_rings_mem_lem_224 d2 m), ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]
  obtain ⟨K, _, K0, K1, K2⟩ := fin c₀
  have le : adjoin ℚ (Set.range (IsConvexMeasureLePred C M 𝒜 c₀ x)) ⊔ E ≤ K :=
    sup_le (adjoin_le_iff.2 (Set.range_subset_iff.2 K2)) (le_sup_right.trans K0)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI sum_exists_of_lin_indep_lem : NumberField ↥(adjoin ℚ (Set.range (IsConvexMeasureLePred C M 𝒜 c₀ x)) ⊔ E) := {}
  have matrixLinearDef_900 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  refine ⟨_, sum_exists_of_lin_indep_lem, fun j => le_sup_left (b := E) (subset_adjoin _ _ ⟨j, rfl⟩), fun z w => le_sup_right (b := E) (e1 z w),
    polynomial_rings_le_lem_1454 (Y := A 31 b) (Finset.sum_empty.ge.trans (sum_mem_of_ideal_lem_10 ∅ (by simp))) finrank_pos ((LinearMap.finrank_le_finrank_of_injective
      (f := (inclusion le).toLinearMap) (inclusion le).injective).trans (K1.trans ((Nat.mul_le_mul (finrank_sup_le _ _)
        Finset.card_image_le).trans ((mul_assoc _ _ _).trans_le (Nat.mul_le_mul_left _ CoreArithmeticNs3740)))))
      ((MatrixLinearNs2372.CoreArithmeticInjNs.ArtinGaloisNs1388.P.AbelianHeightsNs278 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      ((le_trans (by rw [pow_two]; nlinarith only []) (tensorPower (b := A 31 b) (k := 2) le_rfl (by omega))).trans
        (by rw [mono_eq_lem_66]; exact core_arithmetic_le_lem_4240 (by omega) b))⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ fun q : ℕ => (q : ℤ) ∣ discr k ∨
    ∃ O : ValuationSubring ℂ, O.valuation (q : ℂ) < 1 ∧ ArtinGaloisNs2700 C y O]
  refine add_le_add (sum_mem_of_ideal_lem_10 _ fun q h => (Finset.mem_filter.1 h).imp_left Nat.prime_of_mem_primeFactors)
    ((Finset.sum_le_sum_of_subset_of_nonneg (t := ((A 30 b).factorial * (discr E).natAbs).primeFactors) (fun q h => ?_)
      fun q _ _ => matrixLinearDef_900 q).trans ?_)
  swap
  · rw [← Real.log_prod fun q h => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors h).ne', ← Nat.cast_prod]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero CoreArithmeticNs2152) (Nat.prod_primeFactors_dvd _)).trans CoreArithmeticNs1616))
  obtain ⟨h, h'⟩ := Finset.mem_filter.1 h
  have qp := Nat.prime_of_mem_primeFactors h
  refine Nat.mem_primeFactors.2 ⟨qp, by_contra fun nd => ?_, CoreArithmeticNs2152⟩
  obtain ⟨O, σ, v, polynomial_rings_eq_lem_5384, b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_ne_zero_lem_412 _ q qp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors h))
  have artinGaloisDef_678 : ∀ b ∈ E, σ b = b := fun b w => by_contra fun z =>
    nd ((Int.natCast_dvd.1 (r2 _ q O σ qp v polynomial_rings_eq_lem_5384 ⟨_, w, z⟩)).mul_left _)
  obtain ⟨γ, g, j, h⟩ := key σ (fun b w => by_contra fun z => h' (.inl (r2 k q O σ qp v polynomial_rings_eq_lem_5384 ⟨b, w, z⟩))) artinGaloisDef_678
  obtain ⟨s, s1, s2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M L.1 LinearRecurrenceNs110).1.model.ne x m)
  obtain ⟨K', _, -, -, PolynomialRingsNs1298⟩ := fin s
  have polynomialRingsDef_390 := hN q qp (not_le.1 fun z => nd ((qp.dvd_factorial.2 z).mul_right _)) O v x m γ g s
    (fun ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => h' (.inr ⟨O, v, t, by simpa only [core_arithmetic_eq_lem_20128 p] using t1, (core_arithmetic_ne_zero_lem_678 p t).1 t2,
      by simpa only [core_arithmetic_eq_lem_20128 p] using matrix_linear_le_lem_2088⟩)) s1 ((artin_galois_eq_zero_lem_948 j s).2 s1) fun i => ⟨s2 i, by
        rw [← artin_galois_exists_lem_230 j]
        exact polynomial_rings_eq_lem_5384 _ (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, PolynomialRingsNs1298 (.inl i)⟩ : K'))) (s2 i)⟩
  obtain ⟨F, hF⟩ := artin_galois_iff_lem_848 σ
  exact polynomial_rings_eq_lem_4406 ((hF b).1 (sup_le (c := F) (adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hF _).2 ((h c₀ i).trans
    (congrFun (artin_galois_eq_lem_8524 C L polynomialRingsDef_390 m c₀) i)))) (fun z w => (hF z).2 (artinGaloisDef_678 z w)) mvpoly_poly_eq_lem_1986))

end PureShimura.Z.ConvexMeasureSitesNs
