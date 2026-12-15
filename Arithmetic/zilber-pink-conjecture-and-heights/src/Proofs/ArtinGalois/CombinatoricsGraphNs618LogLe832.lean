module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart15
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart42
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceLePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEqPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field


theorem ArtinGaloisNs1464.log_le_lem_832 {s₀ : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : ConvexMeasureNs326 c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.artin_galois_le_lem_1846
  have h_ne_zero_hyp_1506 : 0 < s₀.G := by linarith [s₀.polynomial_rings_le_lem_1844]
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.combinatorics_graph_le_lem_1502
  have h_mem_hyp_2608 : 0 < s₀.Y := by linarith [s₀.combinatorics_graph_le_lem_1878]
  have h1 := Real.log_le_log (pow_pos (mul_pos h_ne_zero_hyp_1696 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul h_ne_zero_hyp_1696.ne' (by linarith)] at h1
  push_cast at h1
  have h_log_height_hyp_12 : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.log_le_lem_88
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_step_hyp_26470 := s₀.log_le_lem_180
  rw [Real.log_div h_ne_zero_hyp_1506.ne' s₀.polynomial_rings_lt_lem_40.ne'] at h_step_hyp_26470
  have he1 : s₀.e ≤ 1 := le_trans s₀.tot_deg_le_lem_36 (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.polynomial_rings_lt_lem_40.le he1
  rw [Real.log_mul h_ne_zero_hyp_1696.ne' h_ne_zero_hyp_1506.ne']
  have h_card_hyp_30 : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) h_log_height_hyp_12
  have h_log_le_hyp_372 : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem prime_card_le_lem_12 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : IsExpGaloisExistsPred L)
    (hC : IsLogCardExistsPred4 L) (hR : IsPrimeCardExistsPred2 L) (h_step_hyp_19436 : IsCardGaloisExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.ArtinGaloisNs1530 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : CoreArithmeticNs226 L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ primeAbsDef_8 L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (scheme_eq_lem_284 : κ → TowerConstants g Lp) (iA artinGaloisDef_970 : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1) → (∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0) →
      (∀ α, (scheme_eq_lem_284 α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (artinGaloisDef_970 α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, CoreArithmeticNs3170 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (sumDef_204 : κ → ℕ) [∀ α, NeZero (sumDef_204 α)] (matrix_linear_exists_lem_1364 : ℕ) [NeZero matrix_linear_exists_lem_1364] (z : ℝ),
      (∀ α, sumDef_204 α = w.m0 * N₀ * u α * v₁) → (∀ α, matrix_linear_exists_lem_1364 = sumDef_204 α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((scheme_eq_lem_284 α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log matrix_linear_exists_lem_1364 ≤ z → z ≤ sc.T →
    ∀ (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc₁ 1 (sumDef_204 α) (g.sumDef_520 (iA α) (artinGaloisDef_970 α)))
      (JB : ∀ α, w.ConvexMeasureNs1206 sc σ matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))) (R complex_analytic_eq_lem_248 sumDef_148 ε : ℝ),
      w.CoreArithmeticNs3442 prop_fld_1008 R complex_analytic_eq_lem_248 ε → w.CoreArithmeticNs3442 JB R sumDef_148 ε → 1 ≤ R → R ^ c ≤ g.β → complex_analytic_eq_lem_248 ≤ sc.G → sumDef_148 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (CoreArithmeticNs226 L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.artinGaloisDef_1328 < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → CoreArithmeticNs226 L → ℝ) (val_fld_2002 : CoreArithmeticNs226 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ val_fld_2002 p) →
      (∀ p, 0 ≤ val_fld_2002 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.galoisLogCardDef p * ∑ α,
          ((g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)).wittSubspaceDef_534 (top α) (s α p) p.1.P +
            ((scheme_eq_lem_284 α).convexMeasureDef_840 (iA α)).wittSubspaceDef_534 (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        complex_analytic_eq_lem_248 + sumDef_148 - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.galoisLogCardDef p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ε * val_fld_2002 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.artinGaloisDef_1328 ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_eq_hyp_4186⟩ := ArtinGaloisNs2172.artin_galois_eq_lem_8942 hC
  obtain ⟨cG, h_step_hyp_51928⟩ := ArtinGaloisNs2172.artin_galois_exists_lem_828 hH hR h_step_hyp_19436
  obtain ⟨c₁, h_step_hyp_39154, h_step_hyp_34410, hc₁⟩ : ∃ c₁ : ℕ, mvpoly_poly_coeff_le_lem_92 ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨mvpoly_poly_coeff_le_lem_92 + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := artin_galois_le_of_galois_lem L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', h_step_hyp_60338⟩ := artin_galois_le_of_galois_lem L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_step_hyp_6722 hη σ q₀ p₀ hp₀ h_step_hyp_12726 hq₀ κ _ _ hκ Lp scheme_eq_lem_284 iA artinGaloisDef_970 hK h_le_hyp_3356 h_step_hyp_3272
    h_finite_hyp_210 h_ne_zero_hyp_1426 h_le_hyp_7762 d hi top Qs hQs N₀ u v' v₁ sumDef_204 _ matrix_linear_exists_lem_1364 _ z h_mem_hyp_18 h_step_hyp_45578 hu hv₁ hN₀ hz h_eq_hyp_6356 prop_fld_1008 JB R complex_analytic_eq_lem_248 sumDef_148 ε h_step_hyp_15192 h_le_hyp_15198
    hR1 h_le_hyp_7986 hDA h_step_hyp_40508 hε0 prop_fld_734 Ps hPs s val_fld_2002 hs h_le_hyp_2948 h_le_hyp_4212 a₂ ha₂ h_step_hyp_37766 htop
  have h_step_hyp_61688 : 1000 * (mvpoly_poly_coeff_le_lem_92 + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have h_eq_hyp_5226 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', h_le_hyp_178⟩ := hI' w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) h_step_hyp_6722)
  obtain ⟨val_fld_3164, h_step_hyp_46358⟩ := h_step_hyp_60338 w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) h_step_hyp_6722)
  have matrix_linear_le_lem_796 : ∀ s₀ : CoreArithmeticNs3364, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.log_le_fld_60
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.core_arithmetic_le_lem_838
    have h_mem_hyp_2608 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.combinatorics_graph_le_lem_1878])
    have h2 := mul_le_mul_of_nonneg_right hn h_mem_hyp_2608
    linarith
  let val_fld_582 : CoreArithmeticNs3364 := { sc' with n := 1, core_arithmetic_le_lem_838 := le_rfl, log_le_fld_60 := by simpa using matrix_linear_le_lem_796 sc' }
  let h_step_hyp_62008 : CoreArithmeticNs3364 := { val_fld_3164 with n := 1, core_arithmetic_le_lem_838 := le_rfl, log_le_fld_60 := by simpa using matrix_linear_le_lem_796 val_fld_3164 }
  have h_step_hyp_49958 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.artin_galois_le_lem_1846]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ h_step_hyp_49958
  let D : ArtinGaloisNs2172 w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ sumDef_204 matrix_linear_exists_lem_1364 :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, exp_eventually_lem_18 := h_step_hyp_6722, prop_fld_2004 := hη, σ := σ, q₀ := q₀, p₀ := p₀, val_fld_1670 := hp₀, prop_fld_272 := h_step_hyp_12726,
      prop_fld_2394 := hq₀, card_le := hκ, Lp := Lp, scheme_eq_lem_284 := scheme_eq_lem_284, iA := iA, artinGaloisDef_970 := artinGaloisDef_970, core_arithmetic_ne_lem_180 := hK, exp_le_fld_16 := h_le_hyp_3356,
      tiles := h_step_hyp_3272, prop_fld_364 := h_finite_hyp_210, prop_fld_1132 := h_ne_zero_hyp_1426, prop_fld_262 := h_le_hyp_7762, Qs := Qs, prop_fld_1326 := hQs, u := u, v' := v',
      v₁ := v₁, z := z, prop_fld_952 := h_mem_hyp_18, prop_fld_516 := h_step_hyp_45578, card_le_fld_26 := hu, prop_fld_1288 := hv₁, prop_fld_2150 := hN₀, val_fld_4556 := hz,
      core_arithmetic_le_lem_4808 := h_eq_hyp_6356, prop_fld_1008 := prop_fld_1008, JB := JB, R := R, complex_analytic_eq_lem_248 := complex_analytic_eq_lem_248, sumDef_148 := sumDef_148, ε := ε, val_fld_5160 := h_step_hyp_15192, val_fld_6306 := h_le_hyp_15198,
      prop_fld_898 := hR1, prop_fld_950 := h_le_hyp_7986, prop_fld_1762 := hDA, prop_fld_1282 := h_step_hyp_40508, prop_fld_312 := hε0, card_le_lem_534 := prop_fld_734, Ps := Ps,
      prop_fld_2152 := hPs, s := s, val_fld_2002 := val_fld_2002, prop_fld_460 := hs, polynomial_rings_le_lem_132 := h_le_hyp_2948, prop_fld_1226 := h_le_hyp_4212, a₂ := a₂,
      prop_fld_528 := ha₂, prop_fld_1508 := h_step_hyp_37766, exp_fld := htop, sc' := sc', val_fld_582 := val_fld_582, val_fld_3164 := val_fld_3164, h_step_hyp_62008 := h_step_hyp_62008,
      inner' := h_le_hyp_178, val_fld_4912 := h_step_hyp_46358, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      val_fld_2232 := rfl, val_fld_1398 := rfl, Y₁' := rfl, h_step_hyp_17712 := rfl, h_step_hyp_7404 := rfl, h_step_hyp_31024 := rfl, h_step_hyp_59484 := rfl, h_step_hyp_46354 := rfl,
      h_step_hyp_52108 := rfl, h_step_hyp_5216 := rfl, h_step_hyp_770 := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      convex_measure_le_lem_744 := Nat.ceil_pos.mpr (by linarith), convex_measure_le_lem_1188 := Nat.le_ceil _,
      exp_le_lem_612 := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 (κ × Fin D.N → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) ∅
  let X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364 := fun i o => E o i
  have hX : MatrixLinearNs1134 fun o i => X i o := hE
  obtain ⟨mvpolyPolyDef_1426, core_arithmetic_lt_lem_170, hyA, h_sum_le_hyp_20, h_mem_hyp_3324, h_mem_hyp_1420, h_step_hyp_38314, h_step_hyp_6948⟩ := h_eq_hyp_4186 D h_step_hyp_39154 (by omega) X hX
  obtain ⟨ŷ, MatrixLinearNs1282, witt_fld, _, Z, IsConvexMeasureExistsPred82, h_step_hyp_7458, h_step_hyp_17112, h_step_hyp_23968, h_step_hyp_40588, hS1, hS2, val_fld_3972, h_sum_hyp_320, hcap, hip, h_step_hyp_16176⟩ :=
    h_step_hyp_51928 D h_step_hyp_34410 (by omega) h_eq_hyp_5226 X hX
  obtain ⟨B₁, B₂, h_le_hyp_13314, hB₁, h_le_hyp_3046, hB₂, hΦ₁, hΦ₂, h_mem_hyp_926⟩ := ArtinGaloisNs1464.witt_subspace_le_of_matrix_zmod_lem D hc₁ (by omega) hX
  have h_le_hyp_1904 : (1 : ℝ) ≤ D.val_fld_3164.T := by linarith [D.val_fld_3164.artin_galois_le_lem_1846]
  have h_ne_hyp_148 : 1 ≤ w.artinGaloisDef_1328 := by
    obtain ⟨-, -, m₀, -, -, hm0, matrix_eq_lem_588, -⟩ := h_step_hyp_6722.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have h_le_hyp_2062 : (1 : ℝ) ≤ D.sc'.T := h_step_hyp_49958
  have log_le_fld_16 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.convex_measure_le_lem_744
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ mvpoly_poly_coeff_le_lem_92 with hR₁
  have h_le_hyp_12184 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le log_le_fld_16 D.prop_fld_898) h_le_hyp_2062)
  set PolynomialRingsNs1156 : ℝ := max R₁ (D.val_fld_3164.T ^ (c₁ + 110)) with hRs
  set ComplexAnalyticNs18 : ℝ := max (max (D.N * D.complex_analytic_eq_lem_248 + R₁) (D.N * D.sumDef_148 + R₁)) (D.g.β * D.val_fld_3164.T ^ c₁) with h_step_hyp_1650
  have h_ne_zero_hyp_800 : 0 ≤ D.complex_analytic_eq_lem_248 := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w D.val_fld_5160
  have h_le_hyp_1894 : 0 ≤ D.sumDef_148 := CoreArithmeticNs3442.tensor_liouville_le_lem_6 w D.val_fld_6306
  have h_le_hyp_13620 : 1 ≤ PolynomialRingsNs1156 := le_max_of_le_left h_le_hyp_12184
  have h_step_hyp_19836 : ∀ j : ℕ, 0 ≤ D.val_fld_3164.T ^ j := fun j => pow_nonneg (by linarith) j
  have h_ne_zero_hyp_1696 : 0 ≤ D.g.β := D.g.val_fld_5168.le
  have h_le_hyp_15238 : PolynomialRingsNs1156 ≤ R₁ + D.val_fld_3164.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (h_step_hyp_19836 _)) (le_add_of_nonneg_left (by linarith))
  have h_le_hyp_7732 : 0 ≤ ComplexAnalyticNs18 := le_max_of_le_right (mul_nonneg h_ne_zero_hyp_1696 (h_step_hyp_19836 _))
  have h_le_hyp_6840 : ComplexAnalyticNs18 ≤ D.N * D.sc.G + R₁ + D.g.β * D.val_fld_3164.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.prop_fld_1762 (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.prop_fld_1282 (Nat.cast_nonneg D.N)
    have h_mem_hyp_3552 := mul_nonneg h_ne_zero_hyp_1696 (h_step_hyp_19836 c₁)
    have h_ne_zero_hyp_1506 : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.artin_galois_le_lem_1846, D.sc.polynomial_rings_le_lem_1844])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_step_hyp_18038 : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.ConvexMeasureNs14 x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.ConvexMeasureNs14 x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.val_fld_3164.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.val_fld_3164.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_le_hyp_1904)
  have hρ : (0 : ℝ) < (⌈D.val_fld_3164.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have h_log_le_hyp_998 : 0 ≤ Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_le_hyp_1904)
  have h_step_hyp_49268 : D.val_fld_3164.T ^ (c₁ + 110) ≤ 22 * PolynomialRingsNs1156 + 56 := by
    have := le_max_right R₁ (D.val_fld_3164.T ^ (c₁ + 110)); linarith
  have h_le_hyp_2232 : D.val_fld_3164.T ^ cG ≤ D.val_fld_3164.T ^ (c₁ + 110) := pow_le_pow_right₀ h_le_hyp_1904 (by omega)
  have h_exists_hyp_292 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * PolynomialRingsNs1156 + 56)
      (2 * ComplexAnalyticNs18 + 2 * B₁ + 100 * w.artinGaloisDef_1328 * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹)) ∧
      IsConvexMeasureExistsPred128 S₁ ∧ dist S₁ MatrixLinearNs1282 ≤ (D.val_fld_3164.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, h_step_hyp_20084⟩ := h_sum_hyp_320
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hS₁.fin, h_step_hyp_20084⟩
    have h1 : D.g.β * D.val_fld_3164.T ^ cG ≤ ComplexAnalyticNs18 :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_1904 h_step_hyp_34410) h_ne_zero_hyp_1696)
    have h2 : 0 ≤ 100 * (w.artinGaloisDef_1328 : ℝ) * PolynomialRingsNs1156 * Real.log (100 * PolynomialRingsNs1156 / (D.val_fld_3164.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_log_le_hyp_998
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * PolynomialRingsNs1156 + 56) B₂ ∧ IsConvexMeasureExistsPred128 f ∧
      dist f ((⌈D.val_fld_3164.T ^ 10⌉₊ : ℝ).toNNReal • D.IsCoeffExistsPred14 X) ≤ (D.val_fld_3164.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, artin_galois_eq_lem_6832⟩ := h_mem_hyp_926
    exact ⟨f, hf.mono h_step_hyp_49268 le_rfl, Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hf.fin, artin_galois_eq_lem_6832⟩
  have h_step_hyp_50178 : w.logSumDef_14 (D.ν X) mvpolyPolyDef_1426 ≤ D.N * (D.complex_analytic_eq_lem_248 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
      ((D.g.convexMeasureDef_346 (D.iA α) (D.artinGaloisDef_970 α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.artinGaloisDef_970 α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 := by simpa only [sub_sub] using h_mem_hyp_3324
  have h_matrix_eq_hyp_2 : w.logSumDef_14 (D.ν X) core_arithmetic_lt_lem_170 ≤ D.N * (D.sumDef_148 - ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ α,
      (((D.scheme_eq_lem_284 α).convexMeasureDef_840 (D.iA α)).wittSubspaceDef_534 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.artinGaloisDef_678 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.artinGaloisDef_1328 * D.ε * D.idealDef_12 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvpoly_poly_coeff_le_lem_92 := by simpa only [sub_sub] using h_step_hyp_6948
  have h_le_hyp_3492 : 0 ≤ 4 * (w.artinGaloisDef_1328 : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.prop_fld_312 (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have h_le_hyp_2456 : 0 ≤ (D.val_fld_3164.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (h_step_hyp_19836 5)) (Real.sqrt_nonneg _)
  have h_eq_hyp_3630 := D.artin_galois_prop_lem_2306 hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (h_mem_hyp_1420.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) h_step_hyp_50178 h_matrix_eq_hyp_2 h_sum_le_hyp_20 h_step_hyp_38314
    (h_step_hyp_18038 hΦ₁ (le_max_right _ _) le_rfl) (h_step_hyp_18038 hΦ₂ (le_max_right _ _) le_rfl) IsConvexMeasureExistsPred82 ⟨h_step_hyp_7458, h_step_hyp_17112, h_step_hyp_23968⟩ h_step_hyp_40588
    ⟨hS1, hS2, val_fld_3972⟩ h_exists_hyp_292 hFa hcap hip h_step_hyp_16176 h_le_hyp_13620 h_le_hyp_7732 h_le_hyp_13314 h_le_hyp_3046 hδ hδ1 hδ hδ1 hρ h_le_hyp_3492 h_le_hyp_2456
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := ArtinGaloisNs1464.log_le_lem_832 hc₁ h_le_hyp_178.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.artin_galois_prop_of_sqrt_card_lem (absDef_436 := w.logSumDef_12 (D.ν X)) h_step_hyp_39154 (by omega) h_step_hyp_61688 rfl rfl (Nat.le_ceil _) h_le_hyp_13314 hB₁ h_le_hyp_3046 hB₂
    h_le_hyp_2456 le_rfl (AnalyticZeroFree.Field.Quantitative.artin_galois_le_lem_3294 _) (D.sqrt_card_sum_le_lem_6 hX) hG' (fun p hp α => D.exp_le_lem_104 hp α)
    D.log_sum_mem_lem_10 D.log_disjoint_sum_mem_lem hc₁ h_le_hyp_13620 h_le_hyp_15238 h_le_hyp_7732 h_le_hyp_6840 h_eq_hyp_3630

end AnalyticZeroFree.Field.Quantitative
