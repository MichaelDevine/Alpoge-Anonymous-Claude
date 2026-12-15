module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SqrtLe144
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DisjointSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

private theorem artin_galois_eq_of_galois_lem_14 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)
    (convexMeasureDef_462 : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : towerBound → convexMeasureDef_696 w.D q) (Y : towerBound → convexMeasureDef_696 w.D q') (π : 𝓞 L) :
    w.zmodDef_188 convexMeasureDef_462 U (fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 Y o)) =
      fun ω => U ω - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) q (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (Y ω)) := by
  funext ω j
  simp [coreArithmeticDef_818, zmodDef_370, sub_eq_add_neg]

private theorem artin_galois_le_lem_3090 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  linarith [(sc.computable_exists_lem_38 P hP).2]

private theorem artin_galois_le_lem_238 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g) : sc.T ≤ g.β * sc.T := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  nlinarith

private theorem artin_galois_le_lem_370 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := val_fld_5822.trans (artin_galois_le_lem_238 hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (artin_galois_le_lem_3090 sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hcc) hY).trans hq

private theorem artin_galois_le_lem_2864 {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    coreArithmeticDef_620 x T ≤ coreArithmeticDef_620 y T := by
  unfold coreArithmeticDef_620
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem artin_galois_le_lem_2164 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := abs_le_lem_1040 h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem artin_galois_le_lem_336 {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    coreArithmeticDef_620 τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_lt_hyp_1052 : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [h_lt_hyp_1052] at hτ
  have h_ne_zero_hyp_2010 : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_step_hyp_4510 : u ^ 2 * T ≤ 1 / 60 := by
    have h_eq_hyp_1574 : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [h_eq_hyp_1574]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have h_step_hyp_27254 : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := artin_galois_le_lem_2164 h0 hτ1
    linarith
  have matrixLinearDef_1242 : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold coreArithmeticDef_620
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem artin_galois_le_lem_2246 {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (core_arithmetic_exists_lem_758 : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (h_step_hyp_7622 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have h_ne_zero_hyp_1368 : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h_step_hyp_44916 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have val_fld_3162 : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have h_le_hyp_3528 : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have core_arithmetic_eq_lem_23628 : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) core_arithmetic_eq_lem_23628
      _ = 1e-12 := by norm_num
  have det_eq_lem_132 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left val_fld_2864.le]; nlinarith
  have h_step_hyp_56120 : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left val_fld_2864.le]
    nlinarith [mul_le_mul_of_nonneg_left hz core_arithmetic_exists_lem_758, mul_le_mul_of_nonneg_right hk val_fld_2864.le]
  have h_mem_hyp_3552 : 0 ≤ β * T := by positivity
  have h_le_hyp_2578 : 0 ≤ k * (β * T) := mul_nonneg core_arithmetic_exists_lem_758 h_mem_hyp_3552
  have matrix_linear_exists_of_surj_lem : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs core_arithmetic_exists_lem_758
  have h_step_hyp_60612 : 0 ≤ k * s₀ := mul_nonneg core_arithmetic_exists_lem_758 hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have core_arithmetic_prop_lem_2620 : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul det_eq_lem_132 (by linarith) (by linarith) val_fld_2864.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_44916 (by positivity)
      nlinarith
    have h_eq_zero_hyp_18 : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul matrix_linear_exists_of_surj_lem core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 h_le_hyp_2578
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have core_arithmetic_prop_lem_2620 : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul matrix_linear_exists_of_surj_lem (by linarith) (by linarith) h_le_hyp_2578
    have val_fld_128 : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [val_fld_128]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) h_step_hyp_56120 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk h_step_hyp_44916 he0 val_fld_2864.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul matrix_linear_exists_of_surj_lem a1 (by positivity) h_le_hyp_2578
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul matrix_linear_exists_of_surj_lem (by linarith) (by linarith) h_le_hyp_2578
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have h_step_hyp_47926 : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have core_arithmetic_eq_lem_23628 : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have h_step_hyp_62428 : 0 ≤ k * β := mul_nonneg core_arithmetic_exists_lem_758 hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left h_step_hyp_47926 h_step_hyp_62428
    _ = k * β / (2 * T) := by ring

theorem card_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : IsExpGaloisExistsPred L)
    (hS : IsPrimeCardExistsPred6 L) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g →
    ∀ (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : CoreArithmeticNs226 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (val_fld_2002 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ val_fld_2002) →
      0 ≤ val_fld_2002 → val_fld_2002 ≤ g.β * sc.T →
    ∀ (h_eq_hyp_460 : σ → Type) [∀ α, Fintype (h_eq_hyp_460 α)] [∀ α, Nonempty (h_eq_hyp_460 α)] [∀ α, DecidableEq (h_eq_hyp_460 α)],
      (∀ α, Real.log (Fintype.card (h_eq_hyp_460 α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (towerBound → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, MatrixLinearNs1134 G → ConvexMeasureConeNs14 (r G)) ∧
      ∀ (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (Rx : ∀ α, towerBound → h_eq_hyp_460 α) (G : towerBound → Θ),
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.norm_iff_lem p).b (w.IsZmodEqPred2 J X) ((w.norm_iff_lem p).nu_2 ((core_arithmetic_prop_lem_1546 Finset.univ fun α =>
              (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (X α) ω), injDef_126 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          norm_integral_eq_of_measurable_lem ((core_arithmetic_prop_lem_1546 Finset.univ fun α => (s α).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.artinGaloisDef_1058 convexMeasureDef_462 (X α) ω), injDef_126 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * val_fld_2002 * Real.sqrt (Fintype.card σ * z) ∧
          norm_integral_eq_of_measurable_lem (r G) ≤ 10 * val_fld_2002 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, h_step_hyp_3458⟩ := artin_galois_le_of_galois_lem_8 L hS
  obtain ⟨cH, h_step_hyp_41114⟩ := log_card_le_of_galois_lem_4 L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR convexMeasureDef_462 σ _ _ hcard S hf hi h_step_hyp_30200 q _ z hq hqz h_eq_hyp_6356 J Ω h_step_hyp_14296 h_le_hyp_14074 h_step_hyp_31284 p hP π h_step_hyp_33522 nat_deg_lt_fld_2 h_step_hyp_41560 h_step_hyp_18410
    𝔫 h_step_hyp_36930 h_ideal_le_hyp_16 h_step_hyp_5304 s val_fld_2002 hs h_step_hyp_40234 h_sqrt_card_eq_hyp_2 h_sqrt_hyp h_eq_hyp_460 _ _ _ h_step_hyp_30824
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_3308 : w.ArtinGaloisNs1530 cH sc g := CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (by omega) hR
  have hW : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have h_log_hyp_70 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans h_eq_hyp_6356
  have h_ne_zero_hyp_4 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => artin_galois_le_lem_370 (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := h_step_hyp_41114 w sc g h_step_hyp_3308 convexMeasureDef_462 σ hcard S hf hi h_step_hyp_30200 q h_ne_zero_hyp_4 h_log_hyp_70 J p hP s hs
  set s₀ : ℝ≥0 := val_fld_2002.toNNReal with h_step_hyp_57274
  have h_step_hyp_4372 : (s₀ : ℝ) = val_fld_2002 := Real.coe_toNNReal _ h_sqrt_card_eq_hyp_2
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [h_step_hyp_4372]; exact h_step_hyp_40234 α
  have h_eq_hyp_9780 : (s₀ : ℝ) ≤ g.β * sc.T := by rw [h_step_hyp_4372]; exact h_sqrt_hyp
  have hspec := artin_galois_prop_lem_1414 ST s₀
  refine ⟨ST.CoreArithmeticNs2822, inferInstance, inferInstance, artinGaloisDef_1214 ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.val_fld_1148 α)) (IsArtinGaloisLtPred22 : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)),
      MatrixLinearNs1134 (fun ω α => (U α ω, IsArtinGaloisLtPred22 α ω)) →
      dist ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal) U ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22))
        ((w.norm_iff_lem p).nu_2 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs896 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 α ω))) ⊞₂
          w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) IsArtinGaloisLtPred22)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U IsArtinGaloisLtPred22 hUY
    have h := h_step_hyp_3458 w sc g convexMeasureDef_462 S hi q J p s ST h_step_hyp_30200 hf hP hcard hs π h_step_hyp_33522 nat_deg_lt_fld_2 h_step_hyp_41560 h_step_hyp_18410 U IsArtinGaloisLtPred22 hUY
    have e : (fun α => w.zmodDef_188 convexMeasureDef_462 (U α) fun o => -(π * w.artinGaloisDef_1058 convexMeasureDef_462 (IsArtinGaloisLtPred22 α) o)) =
        fun α ω => U α ω - zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (ST.val_fld_1148 α) (π * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem convexMeasureDef_462) (IsArtinGaloisLtPred22 α ω)) :=
      funext fun α => artin_galois_eq_of_galois_lem_14 w convexMeasureDef_462 (U α) (IsArtinGaloisLtPred22 α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', h_mem_hyp_2146, hXe, h_norm_lt_hyp_26⟩ :=
    artin_galois_prop_of_log_card_lem_18 ST h_step_hyp_30200 hf hP hcard hs hs₀ h_eq_hyp_9780 hqz h_eq_hyp_6356 hW π h_step_hyp_33522 nat_deg_lt_fld_2 h_step_hyp_41560 h_step_hyp_18410 hη _ _ G hU'
  have h_step_hyp_20192 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ val_fld_5822 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (h_step_hyp_5304 α)
  have h_step_hyp_12472 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := h_step_hyp_31284 α
    have h2 := ST.prop_fld_2144 α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ val_fld_5822 (by omega)
    have h_ne_zero_hyp_572 : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) h_ne_zero_hyp_572
    nlinarith
  have IsTensorLiouvillePropPred10 := core_arithmetic_prop_of_log_card_lem_24 ST hc h_step_hyp_30200 hf hP hcard hs hs₀ h_eq_hyp_9780 hqz h_eq_hyp_6356 π h_step_hyp_33522 nat_deg_lt_fld_2 h_step_hyp_41560 h_step_hyp_18410 𝔫 h_step_hyp_36930 h_ideal_le_hyp_16 Ω h_step_hyp_14296
    h_step_hyp_20192 h_step_hyp_12472 h_step_hyp_30824 _ _ G Y₀ X'' h_mem_hyp_2146 hXe
  have hnorm := artin_galois_prop_of_ideal_log_lem ST h_step_hyp_30200 hf hP hcard hs hs₀ h_eq_hyp_9780 hqz h_eq_hyp_6356 𝔫 Ω h_step_hyp_14296 h_step_hyp_30824 _ _ G hU'
  refine ⟨?_, by rw [← h_step_hyp_4372]; exact hnorm.1, by rw [← h_step_hyp_4372]; exact hnorm.2⟩
  have h_eq_hyp_1620 : ∀ α, (S α).wittSubspaceDef_534 (hi α) (s α) (p.1.P : ℕ) = s α * (sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594
      (sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold WittSubspaceNs8.wittSubspaceDef_534
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.val_fld_5168 (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.val_fld_5168 (by linarith)) h1
      exact ConvexMeasureNs130.sum_le_lem_1100 (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have h_step_hyp_7622 : 0 ≤ artinGaloisDef_178 ST := Real.sqrt_nonneg _
  have h_le_hyp_7866 : 0 ≤ ST.val_fld_3164.τ := ST.val_fld_3164.core_arithmetic_lt_lem_244.le
  have h_lt_hyp_1052 : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have h_le_hyp_9550 : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hΦ : artinGaloisDef_178 ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold artinGaloisDef_178
    rw [ST.val_fld_3396.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc coreArithmeticDef_620 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.val_fld_3164.τ) (2 * sc.T) ≤ coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          artin_galois_le_lem_2864 (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := artin_galois_le_lem_336 hT (by positivity) le_rfl
  have hF := artin_galois_le_lem_336 hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ coreArithmeticDef_620 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have h_sum_hyp_8 := artin_galois_le_lem_2246 hT g.val_fld_5168 (Nat.cast_nonneg _) hcard h_eq_hyp_6356 s₀.2 h_eq_hyp_9780 ST.e'' h_step_hyp_7622 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (sumIntegralDef sc.n (S α).convex_measure_eq_lem_2594 (sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [h_eq_hyp_1620]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ IsTensorLiouvillePropPred10
  have key : ∀ (A B CoreArithmeticNs3744 E2 PolynomialRingsNs606 CoreArithmeticNs2568 ArtinGaloisNs896 R : ℝ), A - CoreArithmeticNs3744 - E2 - PolynomialRingsNs606 ≤ B → CoreArithmeticNs3744 + E2 + PolynomialRingsNs606 + CoreArithmeticNs2568 + ArtinGaloisNs896 ≤ R →
      A - R ≤ B - CoreArithmeticNs2568 - ArtinGaloisNs896 := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ h_norm_lt_hyp_26 h_sum_hyp_8

end AnalyticZeroFree.Field.Quantitative
