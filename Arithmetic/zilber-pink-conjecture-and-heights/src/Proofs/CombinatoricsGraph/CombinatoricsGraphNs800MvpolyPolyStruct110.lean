import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs800FinrankLe162
import Proofs.ArtinGalois.ConvexMeasureSitesNsCardExists38
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R.CombinatoricsGraphNs800
open Matrix Filter Topology PureShimura PureShimura.H PureShimura.Z PureShimura.Z.ConvexMeasureSitesNs PureShimura.Z.MatrixLinearNs466 IntermediateField NumberField
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6 ht IsMvpolyPolyCoeffNeZeroPred ConvexMeasureNs1494 CoreArithmeticNs3752 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 CoreArithmeticNs3204)
open Module (finrank)
open PureShimuraBounds (A PolynomialRingsNs410)
open PureShimuraBounds.Z (tensorPower mono_eq_lem_66)

theorem MvpolyPolyStruct110 (hc : MixedShimuraBounds.IsFinrankSumLePred) (wt : CoreArithmeticNs3752) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : ∀ (K : AlgClosureLoc10) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → ConvexMeasureNs1494 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → ArtinGaloisNs1728 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : AlgClosureLoc10) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      discrFinrankLogDef_6 k ≤ discrFinrankLogDef_6 K + 2 * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  intro K _ κ _ ξ S n Q l hn hS hQ h
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI sum_exists_of_lin_indep_lem : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ CoreArithmeticNs3204 K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => combinatorics_graph_le_lem_994 wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, sum_exists_of_lin_indep_lem, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add le_rfl ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (prime_val_le_lem_6 hQ)

attribute [local irreducible] A
theorem artin_galois_eq_lem_10372 (wt : CoreArithmeticNs3752) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (r2 : IsDiscrPrimeValExistsPred2) (ga : CoreArithmeticNs4000) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (fr : PureShimuraBounds.Z.IsValNeZeroPred6) (supp_coeff_eq_lem_16 : MixedShimuraBounds.IsFinrankSumLePred) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6}
    {b M a : ℕ} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ} (B : PureShimuraBounds.ContainsSpecialLinear b) (CoreArithmeticNs1946 : PureShimuraBounds.Z.PolynomialRingsNs160 C b M 𝒜) {y} {k : AlgClosureLoc10} [NumberField k] {t : ℝ}
    (I : C.ArtinGaloisNs846 k y) (schemes_curves_prop_lem_1272 : ConvexMeasureNs1494 k (ArtinGaloisNs2700 C y) t) {x} (m : x ∈ D.X) (p : MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ 3 y) (C.θ 3 x)) : ∃ (k' : AlgClosureLoc10) (_ : NumberField k'),
      (∀ c₀ j, IsConvexMeasureLePred C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ k') ∧
        discrFinrankLogDef_6 k' + finrank ℚ k' ≤ A 32 b * (discrFinrankLogDef_6 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have L := CoreArithmeticNs1946.lv.1
  have LinearRecurrenceNs110 := primeCardDef L
  have hN := fr D C b M a 𝒜 B CoreArithmeticNs1946
  have z := CoreArithmeticNs1946.sz.1
  obtain ⟨Δ, h_cont_hyp_28, hΔ⟩ := card_exists_lem_38 D L.1
  replace h_cont_hyp_28 : Δ.card ≤ A 31 b := h_cont_hyp_28.trans (PureShimuraBounds.ArtinGaloisNs2270.tensorPower (j := 30) B (PureShimuraBounds.ArtinGaloisNs2270.tensorPower (j := 29) B (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)))
    (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)))
  have hc := MvpolyPolyStruct110 supp_coeff_eq_lem_16 wt f1
  obtain ⟨-, -, ζ, ⟨P, P0, coeffDef_30, -, hP⟩, IsPolynomialRingsIffPred36, e, -, CoreArithmeticNs1616⟩ := fl b {z | PolynomialRingsNs410 b z} B fun _ => id
  rw [← e] at CoreArithmeticNs1616
  haveI := adjoin.finiteDimensional (IsPolynomialRingsIffPred36.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace CoreArithmeticNs1616 : (discr ℚ⟮ζ⟯).natAbs ≤ A 31 b := PureShimuraBounds.ArtinGaloisNs2270.up (j := 1) (Nat.cast_le.1 ((Int.natCast_natAbs _).trans_le CoreArithmeticNs1616.2))
  obtain ⟨S, cS, hS⟩ : ∃ S : Finset (Unit → ℂ), S.card ≤ A 31 b ∧ ∀ σ : ℂ ≃+* ℂ, (fun _ => σ ζ) ∈ S :=
    ⟨(P.aroots ℂ).toFinset.image fun z _ => z, Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (PureShimuraBounds.ArtinGaloisNs2270.up coeffDef_30)))), fun σ => Finset.mem_image.2
        ⟨σ ζ, Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom _ P).trans
          (by rw [hP, map_zero])⟩), rfl⟩⟩
  have CoreArithmeticNs2152 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮ζ⟯)
  have matrixLinearDef_900 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  obtain ⟨k₁, _, l1, matrix_linear_mem_lem_1776, d1, mvpoly_poly_eq_lem_1986⟩ := hc k Unit (fun _ => ζ) S _ _ _ cS (fun σ _ => hS σ) ((wt k).2.1 _ CoreArithmeticNs2152)
    fun O q σ τ qp v polynomial_rings_eq_lem_5384 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v polynomial_rings_eq_lem_5384 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  have matrix_linear_le_lem_2338 : ∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ k₁ := fun z h => adjoin_simple_le_iff.2 (matrix_linear_mem_lem_1776 ()) (e.ge (subset_adjoin _ _ h))
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (IsConvexMeasureLePred C M 𝒜 c₀ x j) = IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s => by
    have IsMatrixLinearExistsPred624 := s _ (matrix_linear_le_lem_2338 _ CoreArithmeticNs1946.sz.2.1)
    have matrix_linear_mem_lem_616 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := core_arithmetic_eq_zero_lem_426 C L.1 LinearRecurrenceNs110 matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_20128 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a1 a2, ga D C M _ 𝒜 σ x _ u L matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 a1 a2⟩
  obtain ⟨k₂, sum_exists_of_lin_indep_lem, sqrtNormIntegralDef, matrix_linear_ne_zero_lem_38, d2, polynomial_rings_eq_lem_4406⟩ := hc k₁ _ (fun j : _ × _ => IsConvexMeasureLePred C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => IsConvexMeasureLePred C M 𝒜 j.1 (arithmeticAction δ x) j.2) _ _ _ (Finset.card_image_le.trans h_cont_hyp_28)
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← artin_galois_eq_lem_8524 C L d3 (polynomial_rings_mem_lem_224 d2 m), ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right])
    (artin_galois_prop_of_prime_val_lem_2 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 schemes_curves_prop_lem_1272) ((wt k₁).2.1 _ (A 30 b).factorial_pos)) fun O q σ τ qp v polynomial_rings_eq_lem_5384 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M L.1 LinearRecurrenceNs110).1.model.ne x m)
      have polynomialRingsDef_390 := hN q qp (not_le.1 fun l => h' (.inr ((v1 O _).lt_of_ne fun z =>
        v.ne (val_eq_lem_110 O (Nat.dvd_factorial qp.pos l) z)))) O v x m γ g s
        (fun ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => h' (.inl ⟨t, by simpa only [core_arithmetic_eq_lem_20128 p] using t1, (core_arithmetic_ne_zero_lem_678 p t).1 t2,
          by simpa only [core_arithmetic_eq_lem_20128 p] using matrix_linear_le_lem_2088⟩)) s1 ((artin_galois_eq_zero_lem_948 j s).2 s1) fun i => ⟨s2 i, by
            rw [← artin_galois_exists_lem_230 j, show τ (linear_recurrence_le_lem (C.θ M) s x i) = σ (linear_recurrence_le_lem (C.θ M) s x i) from e (s, .inl i)]
            exact polynomial_rings_eq_lem_5384 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (artin_galois_eq_lem_8524 C L polynomialRingsDef_390 m i.1) i.2)
  have MatrixLinearNs766 : (0 : ℝ) ≤ A 31 b := Nat.cast_nonneg _
  have matrix_linear_eq_lem_6526 : ∀ {q : ℕ}, q ≤ A 31 b → A 31 b * Real.log q ≤ A 31 b * A 31 b := fun h =>
    mul_le_mul_of_nonneg_left ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 h)) MatrixLinearNs766
  refine ⟨k₂, sum_exists_of_lin_indep_lem, fun c₀ j => matrix_linear_ne_zero_lem_38 (c₀, j), fun z h => sqrtNormIntegralDef (matrix_linear_le_lem_2338 z h), (matrix_linear_prop_of_mvpoly_poly_lem_16 zero_le_two MatrixLinearNs766 (matrixLinearDef_900 _) MatrixLinearNs766 (matrixLinearDef_900 _) (log_height_finrank_log_ne_zero_lem k) (prime_val_le_lem_6 schemes_curves_prop_lem_1272) (finrank_le_lem_162 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans (mul_le_mul_of_nonneg_right ?_
      (add_nonneg (add_nonneg (log_height_finrank_log_ne_zero_lem k) (prime_val_le_lem_6 schemes_curves_prop_lem_1272)) (sq_nonneg _)))⟩
  have a1 := matrix_linear_eq_lem_6526 CoreArithmeticNs1616
  have a2 := matrix_linear_eq_lem_6526 (PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 30) B le_rfl)
  have a3 : ((A 31 b + 3 : ℕ) : ℝ) ^ 5 ≤ A 32 b := by
    exact_mod_cast (tensorPower le_rfl (le_add_right (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))).trans_eq (mono_eq_lem_66 1 31 b)
  push_cast at a3
  generalize (A 31 b : ℝ) = X at MatrixLinearNs766 a1 a2 a3 ⊢
  nlinarith [pow_nonneg MatrixLinearNs766 2, pow_nonneg MatrixLinearNs766 3, pow_nonneg MatrixLinearNs766 4, pow_nonneg MatrixLinearNs766 5]
end MixedShimura.R.CombinatoricsGraphNs800
