import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.ArtinGalois.ConvexMeasureSitesNsEqPrime42
import Proofs.AbelianHeights.MatrixLinearNs466LogHeightFinrank
import Proofs.TensorLiouville.MatrixLinearNs466TensorLiouvilleExists

set_option autoImplicit false
noncomputable section
namespace MixedShimura.R.CombinatoricsGraphNs800
open Matrix Filter Topology PureShimura PureShimura.H PureShimura.Z PureShimura.Z.ConvexMeasureSitesNs PureShimura.Z.MatrixLinearNs466 IntermediateField NumberField
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6 ht IsMvpolyPolyCoeffNeZeroPred ConvexMeasureNs1494 CoreArithmeticNs3752 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 CoreArithmeticNs3204)
open Module (finrank)

section
variable {k : AlgClosureLoc10} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem finrank_le_lem_162 (k : AlgClosureLoc10) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem prime_val_le_lem_6 (h : ConvexMeasureNs1494 k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (finrank_le_lem_162 k))
theorem combinatorics_graph_le_lem_994 (wt : CoreArithmeticNs3752) (h : ConvexMeasureNs1494 k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : ConvexMeasureNs1494 k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem artin_galois_prop_of_prime_val_lem_2 (wt : CoreArithmeticNs3752) (h : ConvexMeasureNs1494 k P s) (h' : ConvexMeasureNs1494 k Q t) : ConvexMeasureNs1494 k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem matrix_linear_eq_lem_192 (supp_coeff_eq_lem_16 : IsFinrankSumExistsPred14) (wt : CoreArithmeticNs3752) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : AlgClosureLoc10) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → ConvexMeasureNs1494 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → ArtinGaloisNs1728 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : AlgClosureLoc10) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      discrFinrankLogDef_6 k ≤ discrFinrankLogDef_6 K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := supp_coeff_eq_lem_16
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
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
  refine ⟨_, sum_exists_of_lin_indep_lem, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (prime_val_le_lem_6 hQ)

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (polynomial_rings_lt_lem_158 : 0 ≤ w) (linear_recurrence_eq_lem_96 : 0 ≤ f) (n0 : 0 ≤ n) (h_eq_hyp_7516 : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (matrix_linear_eq_lem_4104 : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a linear_recurrence_eq_lem_96).trans (mul_assoc _ _ _).le)
  have mvpoly_poly_det_exists_lem_2 : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq matrix_linear_eq_lem_4104 b'
  have witt_subspace_eq_lem_2272 := le_mul_of_one_le_right (mul_nonneg e0 polynomial_rings_lt_lem_158) (show 1 ≤ R by linarith)
  have witt_subspace_eq_lem_3180 := le_mul_of_one_le_right (mul_nonneg linear_recurrence_eq_lem_96 n0) (show 1 ≤ R by linarith)
  have witt_subspace_le_lem_560 := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) linear_recurrence_eq_lem_96
  have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_right (mvpoly_poly_det_exists_lem_2.trans r2) (mul_nonneg e0 linear_recurrence_eq_lem_96)
  have val_mem_lem_44 : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem polynomial_rings_eq_zero_of_inj_lem_4 (wt : CoreArithmeticNs3752) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (r2 : IsDiscrPrimeValExistsPred2) (ga : CoreArithmeticNs4000) (fr : IsPrimeValLtPred) (supp_coeff_eq_lem_16 : IsFinrankSumExistsPred14) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) {M a : ℕ}
    {𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ} (L : ConvexMeasureCellNs8 M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : AlgClosureLoc10) [NumberField k] (t : ℝ), C.ArtinGaloisNs846 k y → ConvexMeasureNs1494 k (ArtinGaloisNs2700 C y) t →
      ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ 3 y) (C.θ 3 x) → ∃ (k' : AlgClosureLoc10) (_ : NumberField k'), (∀ c₀ j, IsConvexMeasureLePred C M 𝒜 c₀ x j ∈ k') ∧
        discrFinrankLogDef_6 k' + finrank ℚ k' ≤ c * (discrFinrankLogDef_6 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have LinearRecurrenceNs110 := primeCardDef L
  obtain ⟨N, MatrixLinearNs996, hN⟩ := fr D C M L.1 LinearRecurrenceNs110
  obtain ⟨Δ, hΔ⟩ := abelian_heights_eq_lem_8 D L.1
  obtain ⟨c, c0, hc⟩ := matrix_linear_eq_lem_192 supp_coeff_eq_lem_16 wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 LinearRecurrenceNs110).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 LinearRecurrenceNs110).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have CoreArithmeticNs2152 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have matrixLinearDef_900 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := matrixLinearDef_900 N; have := matrixLinearDef_900 (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I schemes_curves_prop_lem_1272 x m p => ?_⟩
  obtain ⟨k₁, _, l1, matrix_linear_mem_lem_1776, d1, mvpoly_poly_eq_lem_1986⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ CoreArithmeticNs2152)
    fun O q σ τ qp v polynomial_rings_eq_lem_5384 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v polynomial_rings_eq_lem_5384 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ x (arithmeticAction γ x) ∧ ∀ c₀ j, σ (IsConvexMeasureLePred C M 𝒜 c₀ x j) = IsConvexMeasureLePred C M 𝒜 c₀ (arithmeticAction γ x) j := fun σ s => by
    have IsMatrixLinearExistsPred624 := s _ (matrix_linear_mem_lem_1776 ())
    have matrix_linear_mem_lem_616 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := core_arithmetic_eq_zero_lem_426 C L.1 LinearRecurrenceNs110 matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_20128 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 LinearRecurrenceNs110 IsMatrixLinearExistsPred624).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L matrix_linear_mem_lem_616 IsMatrixLinearExistsPred624 a1 a2⟩
  obtain ⟨k₂, sum_exists_of_lin_indep_lem, -, matrix_linear_ne_zero_lem_38, d2, polynomial_rings_eq_lem_4406⟩ := hc k₁ _ (fun j : _ × _ => IsConvexMeasureLePred C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => IsConvexMeasureLePred C M 𝒜 j.1 (arithmeticAction δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← artin_galois_eq_lem_8524 C L d3 (polynomial_rings_mem_lem_224 d2 m), ← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right])
    (artin_galois_prop_of_prime_val_lem_2 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 schemes_curves_prop_lem_1272) ((wt k₁).2.1 N MatrixLinearNs996)) fun O q σ τ _ _ polynomial_rings_eq_lem_5384 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := combinatorics_graph_exists_lem_178 O ((C.base M L.1 LinearRecurrenceNs110).1.model.ne x m)
      have polynomialRingsDef_390 := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ => h' (.inl ⟨t, by simpa only [core_arithmetic_eq_lem_20128 p] using t1, (core_arithmetic_ne_zero_lem_678 p t).1 t2,
          by simpa only [core_arithmetic_eq_lem_20128 p] using matrix_linear_le_lem_2088⟩)) s1 ((artin_galois_eq_zero_lem_948 j s).2 s1) fun i => ⟨s2 i, by
            rw [← artin_galois_exists_lem_230 j, show τ (linear_recurrence_le_lem (C.θ M) s x i) = σ (linear_recurrence_le_lem (C.θ M) s x i) from e (s, .inl i)]
            exact polynomial_rings_eq_lem_5384 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (artin_galois_eq_lem_8524 C L polynomialRingsDef_390 m i.1) i.2)
  exact ⟨k₂, sum_exists_of_lin_indep_lem, fun c₀ j => matrix_linear_ne_zero_lem_38 (c₀, j), matrix_linear_prop_of_mvpoly_poly_lem_16 c0 (Nat.cast_nonneg _) (matrixLinearDef_900 _) (Nat.cast_nonneg _) (matrixLinearDef_900 _) (log_height_finrank_log_ne_zero_lem k) (prime_val_le_lem_6 schemes_curves_prop_lem_1272) (finrank_le_lem_162 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406⟩

theorem abelian_heights_le_lem_14 {r m R H h u c : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (m0 : 0 ≤ m) (ArtinGaloisNs1956 : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) abelianHeightsDef_526
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) ArtinGaloisNs1956).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem finrank_card_exists_lem_6 (lim : OptimalSubvarieties.CombinatoricsGraphNs804) (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (wt : CoreArithmeticNs3752) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (r2 : IsDiscrPrimeValExistsPred2) : IsWittSubspaceEqPred624 :=
    fun complex_analytic_prop_of_mvpoly_poly_lem_14 plus core_arithmetic_eq_of_matrix_lem_476 ga fr supp_coeff_eq_lem_16 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : IsPolynomialRingsEqPred490 D.n ℝ) (k : AlgClosureLoc10) (_ : NumberField k) (ξ : _) (t : ℝ), IsArtinGaloisEqPred1890 C y k ξ ∧ ConvexMeasureNs1494 k (ArtinGaloisNs2700 C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (discrFinrankLogDef_6 k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k sum_exists_of_lin_indep_lem ξ t a b => not_lt.1 fun c => n ⟨y, k, sum_exists_of_lin_indep_lem, ξ, t, a, b, c⟩⟩
  choose y k sum_exists_of_lin_indep_lem η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ AlgebraicNumbers (hyperfilter ℕ) (fun m => linear_recurrence_le_lem (C.θ 3) c₁ (y m)) artin_galois_eq_lem_7014).1
  obtain ⟨p, hp, p1, rfl⟩ := tensor_liouville_exists_lem_88 C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, PolynomialRingsNs498, lv, p0, bas, idealMatrixDetDef⟩ := plus D C p hp c₁ p1
  obtain ⟨x, sqrtNormIntegralDef, hx⟩ := MatrixLinearNs466.lift C lim core_arithmetic_eq_of_matrix_lem_476 n hp p1 l PolynomialRingsNs498 lv p0
  obtain ⟨c, c0, hc⟩ := polynomial_rings_eq_zero_of_inj_lem_4 wt f1 r2 ga fr supp_coeff_eq_lem_16 C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : AlgClosureLoc10 // NumberField k'}, (∀ j, IsConvexMeasureLePred C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @discrFinrankLogDef_6 k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (discrFinrankLogDef_6 (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', h_step_hyp_9210, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', h_step_hyp_9210⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m)) ∧
      (@discrFinrankLogDef_6 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact abelian_heights_le_lem_14 (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (log_height_finrank_log_ne_zero_lem _) (prime_val_le_lem_6 (hr m))) (one_le_pow₀ (finrank_le_lem_162 _))) c0 (hh m)
      ((h0.1 _ (linear_recurrence_le_lem (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_4406 (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ polynomial_rings_eq_lem_4406 _ _).symm).2 mvpoly_poly_eq_lem_1986.2
  have pos : ∀ m, 0 < max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : OptimalSubvarieties.MatrixLinearNs1842.ArtinGaloisNs1188 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@log_height_finrank_log_ne_zero_lem _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), IsConvexMeasureLePred C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : IsConvexMeasureLePred C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have matrix_linear_eq_lem_9940 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = linear_recurrence_le_lem (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    exact funext fun i => (congrFun mvpoly_poly_eq_lem_1986 _).symm.trans ((logSqrtDef_10 C PolynomialRingsNs498 c₀ (x m) i).trans (congrFun polynomial_rings_eq_lem_4406.2.1 i))
  have key := complex_analytic_prop_of_mvpoly_poly_lem_14 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (tensor_liouville_eq_lem_224 sqrtNormIntegralDef hw) bas ⟨c₁, (logSqrtDef_10 C PolynomialRingsNs498 c₀ p c₁).trans (div_self p1)⟩ idealMatrixDetDef
    (1 / 2) one_half_pos
  · obtain ⟨m, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (matrix_linear_eq_lem_9940.and e2)).exists
    replace mvpoly_poly_eq_lem_1986 : absDef_560 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (absDef_560 (linear_recurrence_le_lem (C.θ 3) c₁ (y m))) := mvpoly_poly_eq_lem_1986
    rw [polynomial_rings_eq_lem_4406, max_eq_right polynomial_rings_eq_lem_3516.1] at mvpoly_poly_eq_lem_1986
    linarith [polynomial_rings_eq_lem_3516.1]
  refine (matrix_linear_eq_lem_9940.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact val_iff_lem_104 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem combinatorics_graph_eq_lem_5898 (a : CoreArithmeticStruct268) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (r2 : IsDiscrPrimeValExistsPred2) : IsWittSubspaceEqPred624 := finrank_card_exists_lem_6 a.k.val_fld_2644 a.h0 a.wt dq f1 r2

end MixedShimura.R.CombinatoricsGraphNs800
