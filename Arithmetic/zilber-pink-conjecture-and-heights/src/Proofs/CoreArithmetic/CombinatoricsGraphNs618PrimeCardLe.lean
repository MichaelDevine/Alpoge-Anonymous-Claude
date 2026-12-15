module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpPrimeLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3456
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois2284
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeZmod8
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Mono
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLog
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogCardLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph284
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem prime_card_le_lem_12 (hH : IsExpGaloisExistsPred) (hC : IsLogCardExistsPred4) (hR : IsPrimeCardExistsPred2) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (scheme_eq_lem_284 : σ → TowerConstants g L) (iA artinGaloisDef_970 : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1) → (∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0) →
      (∀ α, (scheme_eq_lem_284 α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (scheme_eq_lem_284 α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (sumDef_204 : σ → ℕ) [∀ α, NeZero (sumDef_204 α)] (matrix_linear_exists_lem_1364 : ℕ) [NeZero matrix_linear_exists_lem_1364],
      (∀ α, sumDef_204 α = (q₀ : ℕ) ^ (n' α + b)) → matrix_linear_exists_lem_1364 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ matrix_linear_exists_lem_1364 →
    ∀ (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc₁ (sumDef_204 α) (g.sumDef_520 (iA α) (artinGaloisDef_970 α)))
      (JB : ∀ α, w.ConvexMeasureNs1206 sc matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))) (R complex_analytic_eq_lem_248 sumDef_148 ε : ℝ),
      w.CoreArithmeticNs3442 prop_fld_1008 R complex_analytic_eq_lem_248 ε → w.CoreArithmeticNs3442 JB R sumDef_148 ε → 1 ≤ R → R ^ c ≤ g.β → complex_analytic_eq_lem_248 ≤ sc.G → sumDef_148 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (val_fld_2002 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ val_fld_2002 P) →
      (∀ P, 0 ≤ val_fld_2002 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).wittSubspaceDef_534 (g.β * Real.exp (artinGaloisDef_970 α * g.η)) (s α P) P +
            ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).wittSubspaceDef_534 (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        complex_analytic_eq_lem_248 + sumDef_148 + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * val_fld_2002 P * Real.sqrt z + val_fld_2002 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_eq_hyp_4186⟩ := hC
  obtain ⟨cN, hName⟩ := exp_prime_le_lem_6 hH hR
  obtain ⟨artinGaloisDef_324, h_step_hyp_378⟩ := core_arithmetic_le_lem_2696 (mvpoly_poly_coeff_le_lem_92 + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (mvpoly_poly_coeff_le_lem_92 + 3) * (mvpoly_poly_coeff_le_lem_92 + 3) := ⟨_, rfl⟩
  obtain ⟨c, h_step_hyp_30108, h_step_hyp_37598, h_step_hyp_5948, h_step_hyp_36208⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * mvpoly_poly_coeff_le_lem_92 + 20 ≤ c ∧ artinGaloisDef_324 ≤ c ∧ cN ≤ c :=
    ⟨c₀ + artinGaloisDef_324 + cN + 20 * mvpoly_poly_coeff_le_lem_92 + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_step_hyp_6722 q₀ hq₀ σ _ _ hσ L scheme_eq_lem_284 iA artinGaloisDef_970 hK h_le_hyp_3356 h_step_hyp_3272 h_finite_hyp_210 h_ne_zero_hyp_1426 h_le_hyp_7762
    n' b k z hn' hk hb h_step_hyp_42728 h_step_hyp_56120 h_eq_hyp_6356 sumDef_204 _ matrix_linear_exists_lem_1364 _ h_mem_hyp_18 h_step_hyp_45578 h_step_hyp_44710 prop_fld_1008 JB R complex_analytic_eq_lem_248 sumDef_148 ε h_step_hyp_15192 h_le_hyp_15198 hR1 h_le_hyp_7986 hDA h_step_hyp_40508 hε0 prop_fld_734
    Ps hPs s val_fld_2002 hs h_le_hyp_2948 h_le_hyp_4212
  rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_step_hyp_22660
  ·
    have h_ne_zero_hyp_1368 := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w h_step_hyp_15192
    have hB0 := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w h_le_hyp_15198
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have h_mem_hyp_3966 : artinGaloisDef_324 ≤ c := by nlinarith
  have h_le_hyp_2026 : cN ≤ c := by nlinarith
  obtain ⟨sc', h_step_hyp_10750, h_step_hyp_49950, h_step_hyp_1420, h'Y, h'T, h_step_hyp_43220, h_step_hyp_38696, h_step_hyp_24420, h'e, h_step_hyp_42502, h_step_hyp_43130, h_step_hyp_25436, h_step_hyp_38950⟩ :=
    h_step_hyp_378 sc g (ConvexMeasureNs326.mono h_mem_hyp_3966 h_step_hyp_6722)
  obtain ⟨val_fld_582, h_step_hyp_16230, h_step_hyp_32606, h_step_hyp_35654, h_step_hyp_12586, h_step_hyp_58574, h_step_hyp_4098, h_step_hyp_20350, h_step_hyp_56752, h_step_hyp_8988, h_step_hyp_18186, h_step_hyp_37438, h_step_hyp_558, h_step_hyp_15718⟩ :=
    h_step_hyp_378 sc₁ g (ConvexMeasureNs326.mono h_mem_hyp_3966 (ConvexMeasureNs326.core_arithmetic_prop_lem_970 h_step_hyp_6722 hω hT he hτ hlo hY))
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith only [sc.artin_galois_le_lem_1846]
  have h_step_hyp_49958 : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ val_fld_5822
  have h_le_hyp_11836 : (1 : ℝ) ≤ val_fld_582.T := by rw [h_step_hyp_58574, hT]; exact one_le_pow₀ val_fld_5822
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_4594 : sc₁.T ≤ val_fld_582.T := by rw [h_step_hyp_58574, hT]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.polynomial_rings_lt_lem_40.le (one_le_pow₀ h_step_hyp_49958)) h_step_hyp_42502
  have h_le_hyp_7398 : sc₁.e ≤ val_fld_582.e := le_trans (le_mul_of_one_le_left sc₁.polynomial_rings_lt_lem_40.le (one_le_pow₀ h_le_hyp_11836)) h_step_hyp_18186
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]) (one_le_pow₀ h_step_hyp_49958)) h_step_hyp_43130
  have h_le_hyp_13424 : sc₁.G ≤ val_fld_582.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.artin_galois_le_lem_1846, sc₁.polynomial_rings_le_lem_1844]) (one_le_pow₀ h_le_hyp_11836)) h_step_hyp_37438
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_6722.2.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by linarith only [sc.combinatorics_graph_le_lem_1878]
  have norm_le_lem_26 : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_1552 : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have polynomial_rings_eq_lem_496 : 0 < g.β := g.val_fld_5168
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have h_step_hyp_35912 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.artin_galois_le_lem_1846]
    have val_fld_6406 : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [h_le_hyp_2972, h_step_hyp_35912]
    nlinarith only [hx, val_fld_6406, mul_le_mul_of_nonneg_left val_fld_6406 hx]
  have h_step_hyp_57820 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * matrix_linear_exists_lem_1364 := by
    rw [h'Y, h_step_hyp_49950]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := h_le_hyp_1552 _ (pow_nonneg h_mem_hyp_2608 _)
      _ ≤ g.β⁻¹ * matrix_linear_exists_lem_1364 := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 norm_le_lem_26) (pow_nonneg h_mem_hyp_2608 _)) h_step_hyp_44710
      _ ≤ sc'.τ * matrix_linear_exists_lem_1364 := by gcongr
  have h_step_hyp_44864 : ∀ α, (sumDef_204 α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [h_mem_hyp_18 α]; push_cast; ring
  have h_le_hyp_330 : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ sumDef_204 α := fun α => by
    rw [h_step_hyp_44864 α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ h_mem_hyp_3552 (by omega)
    have h2 := le_trans h1 hb
    have h3 := h_step_hyp_42728 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have h_step_hyp_35614 : ∀ α, 10 * val_fld_582.Y ^ val_fld_582.n ≤ val_fld_582.τ * sumDef_204 α := fun α => by
    rw [h_step_hyp_12586, h_step_hyp_32606, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := h_le_hyp_1552 _ h_mem_hyp_2608
      _ ≤ g.β⁻¹ * sumDef_204 α := by gcongr; exact h_le_hyp_330 α
      _ ≤ val_fld_582.τ * sumDef_204 α := by gcongr
  have hA' : ∀ α, ∃ J' : w.ConvexMeasureNs1206 val_fld_582 (sumDef_204 α) (g.sumDef_520 (iA α) (artinGaloisDef_970 α)), J'.Y = (prop_fld_1008 α).Y := fun α =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (prop_fld_1008 α) h_step_hyp_16230 h_step_hyp_32606 h_step_hyp_35654 h_step_hyp_12586 h_le_hyp_4594 h_le_hyp_7398 h_le_hyp_13424 h_step_hyp_4098 (h_step_hyp_35614 α)
  choose h_step_hyp_19542 h_step_hyp_60158 using hA'
  have hB' : ∀ α, ∃ J' : w.ConvexMeasureNs1206 sc' matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α)), J'.Y = (JB α).Y := fun α =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (JB α) h_step_hyp_10750 h_step_hyp_49950 h_step_hyp_1420 h'Y hTT' hee' hGG' h_step_hyp_43220 h_step_hyp_57820
  choose h_step_hyp_10880 h_nonempty_hyp_2 using hB'
  have hSA : ∀ α, ∃ J' : w.ConvexMeasureNs1206 val_fld_582 (sumDef_204 α) (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).convex_measure_eq_lem_2594, J'.Y = (prop_fld_1008 α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w (h_step_hyp_19542 α) (g.convex_measure_eq_lem_6636 (h_step_hyp_3272 α).2.2).symm
    exact ⟨J', hJ'.trans (h_step_hyp_60158 α)⟩
  choose h_step_hyp_52494 h_step_hyp_27846 using hSA
  have hSB : ∀ α, ∃ J' : w.ConvexMeasureNs1206 sc' matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).convex_measure_eq_lem_2594, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_19904 w (h_step_hyp_10880 α)
      ((scheme_eq_lem_284 α).convex_measure_eq_lem_3608 (le_trans (h_step_hyp_3272 α).2.1 (h_step_hyp_3272 α).2.2)).symm
    exact ⟨J', hJ'.trans (h_nonempty_hyp_2 α)⟩
  choose h_step_hyp_21792 h_step_hyp_5106 using hSB
  set N : ℕ := ⌈sc'.T ^ mvpoly_poly_coeff_le_lem_92⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 (σ × Fin N → ZMod matrix_linear_exists_lem_1364) ∅
  set PolynomialRingsNs2010 : σ × Fin N → towerBound → ZMod matrix_linear_exists_lem_1364 := fun k ω => E ω k with hLc
  have h_step_hyp_33098 : MatrixLinearNs1134 fun ω k => PolynomialRingsNs2010 k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with h_step_hyp_61992
  haveI h_det_lt_hyp_2 : ∀ α, NeZero (matrix_linear_exists_lem_1364 / sumDef_204 α) := fun α => ⟨(Nat.div_pos (by rw [h_mem_hyp_18 α, h_step_hyp_45578]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : MatrixLinearNs110.ConvexMeasureNs w.A := artinGaloisDef_996 Ps (fun P => core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((PolynomialRingsNs2010 k ω).val : ZMod (P : ℕ)), (PolynomialRingsNs2010 k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith only [sc.artin_galois_le_lem_1846]
  have h_eq_zero_hyp_128 : 20 * mvpoly_poly_coeff_le_lem_92 + 1 ≤ c := by omega
  have h_le_hyp_13272 : 20 * mvpoly_poly_coeff_le_lem_92 ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have h_closed_hyp_40 : sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ h_lt_hyp_1728.le (le_mul_of_one_le_left h_lt_hyp_1728.le h_le_hyp_2972) _)
      (pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith only [sc.combinatorics_graph_le_lem_1878]
  have h_le_hyp_8398 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [h_step_hyp_49950]
    simp only [TowerConstants.convexMeasureDef_840, TowerConstants.card_le_lem_910]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((scheme_eq_lem_284 α).anti (Nat.zero_le i)) (h_le_hyp_7762 α))
    · exact Nat.zero_le _
  have h_step_hyp_32360 : ∀ α, ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).Below (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstants.convexMeasureDef_840] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.val_fld_6058.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.val_fld_5168.le
    · exact absurd rfl hf
  have h_step_hyp_32912 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ matrix_linear_exists_lem_1364 := by
    intro _
    rw [h'Y, h_step_hyp_49950, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ mvpoly_poly_coeff_le_lem_92 ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.val_fld_5168 (by positivity)).le hb20 mvpoly_poly_coeff_le_lem_92)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_hyp_3552 h_le_hyp_13272)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg h_mem_hyp_2608 _)) h_step_hyp_44710
  have h_log_le_hyp_174 : ∀ _ : σ, Real.log matrix_linear_exists_lem_1364 ≤ z := by
    intro _; rw [h_step_hyp_45578]; push_cast; rw [Real.log_pow]; exact h_step_hyp_56120
  have h_step_hyp_21172 : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_hyp_8398)) h_step_hyp_56120
  have h_mem_hyp_532 : z ≤ sc'.T := le_trans h_eq_hyp_6356 hTT'
  have h_eq_hyp_8782 : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_le_hyp_7986
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.val_fld_5168.le h_step_hyp_49958
      _ ≤ (g.β * sc'.T) ^ (mvpoly_poly_coeff_le_lem_92 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_step_hyp_49958) (by omega)
      _ ≤ sc'.G := h_step_hyp_25436
  have h_le_hyp_8004 : sumDef_148 ≤ sc'.G := le_trans h_step_hyp_40508 hGG'
  have h_step_hyp_14296 : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have h_le_hyp_11972 : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [h_step_hyp_61992]
  have h_le_hyp_14074 : ∀ α, sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ Ω α := fun α => by
    rw [h_le_hyp_11972 α]
    exact le_trans h_closed_hyp_40 (le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_11368) (h_step_hyp_42728 α))
  have h_step_hyp_31284 : ∀ α, (Ω α : ℝ) * sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ matrix_linear_exists_lem_1364 := fun α => by
    rw [h_le_hyp_11972 α, h_step_hyp_45578]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans h_closed_hyp_40 hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ h_le_hyp_8398 (hk α)
  have h_step_hyp_36476 : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.val_fld_5168.le h_lt_hyp_1728 hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.val_fld_5168.le)⟩
  have h_step_hyp_44056 : sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ N := Nat.le_ceil _
  have h_not_hyp_44 : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ mvpoly_poly_coeff_le_lem_92 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ mvpoly_poly_coeff_le_lem_92 := one_le_pow₀ h_step_hyp_49958
    have h3 : sc'.T ^ mvpoly_poly_coeff_le_lem_92 * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    have h4 : 2 * sc'.T ^ mvpoly_poly_coeff_le_lem_92 ≤ sc'.T ^ mvpoly_poly_coeff_le_lem_92 * sc.T := by nlinarith only [h2, sc.artin_galois_le_lem_1846]
    linarith only [h1, h2, h3, h4, h_step_hyp_6722.2.2.2.1]
  have h_log_hyp_282 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [h_step_hyp_21172]
  have h_step_hyp_6948 : MatrixLinearNs1134 fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω, (0 : Fin 1)) := by
    have := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_33098 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod matrix_linear_exists_lem_1364) (Fin 1)).symm)
    exact this
  have h_step_hyp_180 : val_fld_582.T = sc'.T := by rw [h_step_hyp_58574, h'T, hT]
  have hfA : ∀ α i, (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).f i ≤ val_fld_582.n := by
    intro α i; rw [h_step_hyp_32606, h1]; simp only [CoreArithmeticNs2422.convexMeasureDef_346]; split_ifs <;> omega
  have h_step_hyp_29226 : ∀ α, (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).Below (g.β * Real.exp (artinGaloisDef_970 α * g.η)) := by
    intro α i _ _ hf
    simp only [CoreArithmeticNs2422.convexMeasureDef_346] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (artinGaloisDef_970 α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.val_fld_6058.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.val_fld_5168.le
    · exact absurd rfl hf
  have h_step_hyp_16482 : ∀ α, val_fld_582.Y ^ val_fld_582.n * (g.β * val_fld_582.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ sumDef_204 α := by
    intro α
    rw [h_step_hyp_12586, h_step_hyp_32606, h1, hY, pow_one, h_step_hyp_180, h_step_hyp_44864 α]
    have hb20 : (g.β * sc'.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_hyp_2972 (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.val_fld_5168 (by positivity)).le this mvpoly_poly_coeff_le_lem_92)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ h_mem_hyp_3552 (by omega))
    have h_step_hyp_10548 : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right h_mem_hyp_2608 (one_le_pow₀ h_mem_hyp_3552)) (h_step_hyp_42728 α)
    exact mul_le_mul h_step_hyp_10548 (le_trans hb20 hb) (by positivity) (by positivity)
  have h_log_hyp_442 : ∀ α, Real.log (sumDef_204 α) ≤ z := by
    intro α
    rw [h_mem_hyp_18 α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg h_le_hyp_8398)) h_step_hyp_56120
  have h_le_hyp_4898 : R ≤ val_fld_582.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_le_hyp_7986
      _ ≤ g.β * val_fld_582.T := le_mul_of_one_le_right g.val_fld_5168.le h_le_hyp_11836
      _ ≤ (g.β * val_fld_582.T) ^ (mvpoly_poly_coeff_le_lem_92 + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_le_hyp_11836) (by omega)
      _ ≤ val_fld_582.G := h_step_hyp_558
  have h_le_hyp_13336 : complex_analytic_eq_lem_248 ≤ val_fld_582.G := le_trans (hG ▸ hDA) h_le_hyp_13424
  have h_step_hyp_10278 : ∀ α, (Ω α : ℝ) * val_fld_582.T ^ mvpoly_poly_coeff_le_lem_92 ≤ sumDef_204 α := fun α => by
    rw [h_le_hyp_11972 α, h_step_hyp_44864 α, h_step_hyp_180]
    exact mul_le_mul_of_nonneg_left (le_trans h_closed_hyp_40 hb) (by positivity)
  have hdvd : ∀ α, sumDef_204 α ∣ matrix_linear_exists_lem_1364 := fun α => by rw [h_mem_hyp_18 α, h_step_hyp_45578]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, sumDef_204 α * (matrix_linear_exists_lem_1364 / sumDef_204 α) = matrix_linear_exists_lem_1364 := fun α => Nat.mul_div_cancel' (hdvd α)
  have h_step_hyp_10502 : ∀ α, Real.log ((matrix_linear_exists_lem_1364 / sumDef_204 α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((matrix_linear_exists_lem_1364 / sumDef_204 α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (h_log_le_hyp_174 α)
  have h_mem_hyp_3324 : MatrixLinearNs1134 fun ω (k : σ × Fin N) => (zmodZmodDef_108 (sumDef_204 k.1) (PolynomialRingsNs2010 k) ω, zmodZmodDef_136 (sumDef_204 k.1) (matrix_linear_exists_lem_1364 / sumDef_204 k.1) (PolynomialRingsNs2010 k) ω) :=
    core_arithmetic_eq_of_zmod_lem_218 (fun k => sumDef_204 k.1) (fun k => matrix_linear_exists_lem_1364 / sumDef_204 k.1) (fun k => hmul k.1) PolynomialRingsNs2010 h_step_hyp_33098
  have h_dvd_hyp_34 : ∀ α, Ω α ∣ sumDef_204 α := fun α => by rw [h_mem_hyp_18 α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨core_arithmetic_lt_lem_170, h_step_hyp_22920, h_step_hyp_12190, h_step_hyp_20300⟩ := h_eq_hyp_4186 w sc' g (ConvexMeasureNs326.mono (by omega) h_step_hyp_38950) σ hσ'
    (fun α => (scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) h_step_hyp_32360
    (fun _ => matrix_linear_exists_lem_1364) z h_step_hyp_32912 h_log_le_hyp_174 h_mem_hyp_532 h_step_hyp_21792 R sumDef_148 ε (CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 w h_step_hyp_5106 h_le_hyp_15198) hR1 h_eq_hyp_8782
    h_le_hyp_8004 hε0 prop_fld_734 Ω h_step_hyp_14296 h_le_hyp_14074 (fun α => h_step_hyp_31284 α) Ps h_step_hyp_36476 s val_fld_2002 hs' h_le_hyp_2948 h_le_hyp_4212 N
    h_step_hyp_44056 h_not_hyp_44 (fun _ => 1) h_log_hyp_282 PolynomialRingsNs2010 (fun _ _ => (0 : Fin 1)) h_step_hyp_6948 ν rfl
    (fun P hP => artin_galois_eq_lem_8168 _ hP)
  obtain ⟨mvpolyPolyDef_1426, h_step_hyp_39700, h_step_hyp_28736, h_step_hyp_52612⟩ := h_eq_hyp_4186 w val_fld_582 g (ConvexMeasureNs326.mono (by omega) h_step_hyp_15718) σ (h_step_hyp_180 ▸ hσ')
    (fun α => g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) hfA (fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η)) h_step_hyp_29226
    sumDef_204 z h_step_hyp_16482 h_log_hyp_442 (h_step_hyp_180 ▸ h_mem_hyp_532) h_step_hyp_52494 R complex_analytic_eq_lem_248 ε (CoreArithmeticNs3442.core_arithmetic_prop_lem_3948 w h_step_hyp_27846 h_step_hyp_15192) hR1 h_le_hyp_4898
    h_le_hyp_13336 hε0 prop_fld_734 Ω h_step_hyp_14296 (h_step_hyp_180 ▸ h_le_hyp_14074) h_step_hyp_10278 Ps (h_step_hyp_180 ▸ h_step_hyp_36476) s val_fld_2002 (h_step_hyp_180 ▸ hs') h_le_hyp_2948 h_le_hyp_4212 N
    (h_step_hyp_180 ▸ h_step_hyp_44056) h_not_hyp_44 (fun α => matrix_linear_exists_lem_1364 / sumDef_204 α) h_step_hyp_10502
    (fun k => zmodZmodDef_108 (sumDef_204 k.1) (PolynomialRingsNs2010 k)) (fun k => zmodZmodDef_136 (sumDef_204 k.1) (matrix_linear_exists_lem_1364 / sumDef_204 k.1) (PolynomialRingsNs2010 k)) h_mem_hyp_3324 ν rfl
    (fun P hP => by
      rw [artin_galois_eq_lem_8168 _ hP]
      congr 2
      funext IsCoreArithmeticLePred110
      congr 1
      exact (zmod_eq_lem_846 _ _ (hmul IsCoreArithmeticLePred110.1) (h_dvd_hyp_34 IsCoreArithmeticLePred110.1) (Nat.pos_of_ne_zero (by have := h_step_hyp_14296 IsCoreArithmeticLePred110.1; omega)) (PolynomialRingsNs2010 IsCoreArithmeticLePred110)).symm)
  have h_le_hyp_10034 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 h_step_hyp_36208
  have h_step_hyp_59564 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ h_lt_hyp_1728.le (le_mul_of_one_le_left h_lt_hyp_1728.le h_le_hyp_2972) cN) (le_trans h_le_hyp_10034 h)
  replace h_step_hyp_59564 := h_step_hyp_59564 b hb
  have h_step_hyp_39892 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_le_hyp_10034 h_mem_hyp_2608) (h_step_hyp_42728 α)
  have h_step_hyp_2666 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ matrix_linear_exists_lem_1364 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 (Nat.mul_le_mul_right _ h_step_hyp_36208)) (pow_nonneg h_mem_hyp_2608 _))
      h_step_hyp_44710
  have h_eq_hyp_1912 := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (ConvexMeasureNs326.mono h_le_hyp_2026 h_step_hyp_6722) q₀ hq₀ L (scheme_eq_lem_284 α) (iA α)
    (artinGaloisDef_970 α) hK h_le_hyp_3356 (h_step_hyp_3272 α).1 (h_step_hyp_3272 α).2.1 (h_step_hyp_3272 α).2.2 (h_finite_hyp_210 α) (h_ne_zero_hyp_1426 α) (h_le_hyp_7762 α) (n' α) b k z (hn' α) (hk α)
    h_step_hyp_59564 (h_step_hyp_39892 α) h_step_hyp_56120 h_eq_hyp_6356 (sumDef_204 α) matrix_linear_exists_lem_1364 (h_mem_hyp_18 α) h_step_hyp_45578 h_step_hyp_2666 (prop_fld_1008 α) (JB α)
  choose S hS using h_eq_hyp_1912
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set IsMatrixLinearNeZeroPred50 : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1) with h_step_hyp_47076
  set yh : w.A.M.F := core_arithmetic_prop_lem_1546 Finset.univ (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) ⊞₂ (2 * r) • IsMatrixLinearNeZeroPred50 with hyh
  have h_le_hyp_4790 : dist ((w.IsZmodEqPred2 (fun k : σ × Fin N => h_step_hyp_52494 k.1) (fun k => zmodZmodDef_108 (sumDef_204 k.1) (PolynomialRingsNs2010 k)) ⊞₂ r • IsMatrixLinearNeZeroPred50) ⊞₂
      (w.IsZmodEqPred2 (fun k : σ × Fin N => h_step_hyp_21792 k.1) PolynomialRingsNs2010 ⊞₂ r • IsMatrixLinearNeZeroPred50)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := artin_galois_prop_lem_2284 w sumDef_204 hdvd Ω (fun α => (prop_fld_1008 α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(prop_fld_1008 α).fix X hX, (prop_fld_1008 α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.polynomial_rings_exists_lem hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) PolynomialRingsNs2010 h_step_hyp_33098
    simp only [CombinatoricsGraphNs232.IsZmodEqPred2, h_step_hyp_27846, h_step_hyp_5106]
    exact key
  rw [h_step_hyp_180] at h_step_hyp_39700 h_step_hyp_28736 h_step_hyp_52612
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (mvpoly_poly_coeff_le_lem_92 + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have h_le_hyp_15104 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_step_hyp_49958) h_step_hyp_44056) hR1) h_step_hyp_49958
  have h_le_hyp_8182 : ((N : ℝ) * R * sc'.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ R₁ := pow_le_pow_right₀ h_le_hyp_15104 (by omega)
  have h_le_hyp_12184 : 1 ≤ R₁ := one_le_pow₀ h_le_hyp_15104
  have h_lt_hyp_178 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ h_step_hyp_49958
  have h_step_hyp_52250 : Loc (fun ω (k : σ × Fin N) => (PolynomialRingsNs2010 k ω).val / Ω k.1) :=
    h_step_hyp_33098.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have h_step_hyp_5806 : IsMatrixLinearNeZeroPred50.integrable_integral_eq_of_tendsto_lem = 0 := (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_step_hyp_52250)).1
  have h_step_hyp_7622 : (r • IsMatrixLinearNeZeroPred50).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_5806, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ h_step_hyp_49958) h_step_hyp_44056
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have h_abs_le_hyp_20 : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have val_fld_5230 := AnalyticZeroFree.CombinatoricsGraphNs230.card_le_of_log_zmod_lem PolynomialRingsNs2010 h_step_hyp_33098 Ω (h_log_le_hyp_174 h_step_hyp_22660.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos h_lt_hyp_1728 3)).ne'
  have norm_le_lem_480 : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos h_lt_hyp_1728 3).le, one_le_pow₀ (n := 3) val_fld_5822]
  have hΦ : w.ConvexMeasureNs14 (r • IsMatrixLinearNeZeroPred50) R₁ B₁ δ :=
    AnalyticZeroFree.CombinatoricsGraphNs230.sqrt_prop_lem_12 w h_step_hyp_52250 r val_fld_5230 hK1 h_abs_le_hyp_20 h_step_hyp_21172 h_eq_hyp_6356 sc.artin_galois_le_lem_1846 hN1 hR1 h'T hδ hr1 norm_le_lem_480 (by omega)
  have h_eq_hyp_8506 : ∀ k : σ × Fin N, MatrixLinearNs1134 (PolynomialRingsNs2010 k) := fun k => (convex_measure_iff_lem_316.mp h_step_hyp_33098).1 k
  have h_step_hyp_28748 : yh.integrable_integral_eq_of_tendsto_lem = 0 :=
    AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_eq_zero_lem_598 _ _ _ (fun k => (hS k.1).2.1 (PolynomialRingsNs2010 k) (h_eq_hyp_8506 k)) h_step_hyp_5806
  have h0 := core_arithmetic_prop_lem_3456 w ν (h_step_hyp_39700.mono h_le_hyp_8182 le_rfl) (h_step_hyp_22920.mono h_le_hyp_8182 le_rfl) h_le_hyp_12184 h_step_hyp_52612 h_step_hyp_20300
    h_step_hyp_28736 h_step_hyp_12190 h_step_hyp_7622 hΦ h_le_hyp_4790 h_step_hyp_28748 h_lt_hyp_178 hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.val_fld_5168.le h_lt_hyp_1728.le) h1
  have h_le_hyp_9196 : 41 ≤ c := by
    have h3 : 3 ≤ mvpoly_poly_coeff_le_lem_92 + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (mvpoly_poly_coeff_le_lem_92 + 3) * (mvpoly_poly_coeff_le_lem_92 + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have h_le_hyp_7246 : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [h_le_hyp_11972 α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ h_lt_hyp_1728.le (le_mul_of_one_le_left h_lt_hyp_1728.le h_le_hyp_2972) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_3552 h_le_hyp_9196
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) h_le_hyp_11368
      _ ≤ _ := h_step_hyp_42728 α
  obtain ⟨hprime, hsize⟩ := CombinatoricsGraphNs230.core_arithmetic_prop_of_log_prime_lem_10 w Ω (fun α => dvd_trans (h_dvd_hyp_34 α) (hdvd α)) h_step_hyp_14296
    sc.artin_galois_le_lem_1846 h_le_hyp_7246 Ps hPs (h_log_le_hyp_174 h_step_hyp_22660.some) h_eq_hyp_6356 PolynomialRingsNs2010 h_step_hyp_33098 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s val_fld_2002 hs0 h_le_hyp_2948 h_le_hyp_4212
  have h_le_hyp_5190 : norm_integral_eq_of_measurable_lem yh.matrix_linear_eq_lem_3254 ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_of_sqrt_card_lem (fun k : σ × Fin N => S k.1 (PolynomialRingsNs2010 k)) IsMatrixLinearNeZeroPred50 r (fun k => (hS k.1).2.2.1 (PolynomialRingsNs2010 k) (h_eq_hyp_8506 k))
      (by rw [h_step_hyp_47076, convex_measure_eq_lem_5852 h_step_hyp_52250]; exact val_fld_5230) (by simp [Fintype.card_prod]) hK1 h_step_hyp_21172 h_eq_hyp_6356 sc.artin_galois_le_lem_1846 norm_le_lem_480 h_step_hyp_28748
  haveI := h_step_hyp_22660
  exact CombinatoricsGraphNs230.combinatorics_graph_prop_of_log_prime_lem_8 sc.artin_galois_le_lem_1846 h'T h_step_hyp_44056 (Nat.ceil_lt_add_one (by positivity)).le hR1 h_le_hyp_7986 h_step_hyp_6722.2.2.2.1
    (hc₀ ▸ h_step_hyp_30108) h_le_hyp_2972 (log_le_lem_1038 hc1 h_step_hyp_6722) rfl h_step_hyp_180 hσ h_step_hyp_21172 h_eq_hyp_6356 hε0 hr1 norm_le_lem_480 hPs h_le_hyp_4212 h0 hprime
    h_le_hyp_5190 (CombinatoricsGraphNs230.combinatorics_graph_le_lem_1380 sc.artin_galois_le_lem_1846) (CombinatoricsGraphNs230.log_sum_le_of_prime_lem_50 val_fld_5822 hPs) hsize

end AnalyticZeroFree
