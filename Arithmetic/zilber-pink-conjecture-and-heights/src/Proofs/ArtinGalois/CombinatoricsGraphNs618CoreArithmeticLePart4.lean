module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart38
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe292

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1620

variable {w : CombinatoricsGraphNs232 L} {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)}
  {s : κ → CoreArithmeticNs226 L → ℝ}

theorem core_arithmetic_le_lem_6802 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 ∧ 100 ≤ w.artinGaloisDef_1328 ∧ w.artinGaloisDef_1328 ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, h_mem_hyp_660⟩ := h.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  exact ⟨(one_le_pow₀ val_fld_5822).trans hW.2.2.1, w.finrank_card_le_lem_22, w.val_fld_6436.hundred, h_mem_hyp_660.2.2⟩

theorem card_le_lem_50 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, h_finrank_le_hyp_120, h_log_le_hyp_210, val_fld_4048⟩ := core_arithmetic_le_lem_6802 h
  have val_fld_5668 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨h_finrank_le_hyp_120.trans ((le_self_pow₀ val_fld_5668 (by norm_num)).trans val_fld_4048), ?_⟩
  have h_dvd_hyp_98 : (100 : ℝ) ≤ w.artinGaloisDef_1328 ^ 8 := h_log_le_hyp_210.trans (le_self_pow₀ val_fld_5668 (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.artinGaloisDef_1328 ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_finrank_le_hyp_120 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.artinGaloisDef_1328 ^ 2 * w.artinGaloisDef_1328 ^ 8 :=
        mul_le_mul h2 h_dvd_hyp_98 (by norm_num) (by positivity)
    _ = w.artinGaloisDef_1328 ^ 10 := by ring
    _ ≤ sc.T := val_fld_4048

theorem card_le_lem_908 (h : ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s) :
    (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, h_finrank_le_hyp_120, h_log_le_hyp_210, val_fld_4048⟩ := core_arithmetic_le_lem_6802 h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_left₀ (by norm_num) h_log_le_hyp_210 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.finrank_card_le_lem_2]
    have h_le_hyp_4022 : (0 : ℝ) ≤ w.artinGaloisDef_1328 := by linarith
    have hc : w.artinGaloisDef_1328 = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_4022]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := h_finrank_le_hyp_120
      _ = (w.artinGaloisDef_1328 ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) val_fld_4048 (by norm_num)
  exact h.card_le_of_finrank_lem hT hd (ConvexMeasureNs1648.log_le_lem_292 sc).2.2

end ArtinGaloisNs1620

theorem artin_galois_le_lem_3142 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (IsCoreArithmeticLePred362 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨h_le_hyp_2972, -, -, -⟩ := ArtinGaloisNs1620.core_arithmetic_le_lem_6802 h
  obtain ⟨h_step_hyp_60940, -⟩ := ArtinGaloisNs1620.card_le_lem_50 h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  set B : ℝ := g.β * sc.T with hB
  have h_step_hyp_44922 : sc.T ≤ B := le_mul_of_one_le_left (by linarith) h_le_hyp_2972
  have h_le_hyp_13302 : g.β ≤ B := le_mul_of_one_le_right h_ne_zero_hyp_1696.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_step_hyp_38314 : d ≤ B := h_step_hyp_60940.trans h_step_hyp_44922
  have hP : ((artinGaloisDef_310 p : ℕ) : ℝ) ≤ sc.T := h.artin_galois_le_lem_2970 p hp
  have hP2 : 2 ≤ artinGaloisDef_310 p := (p.1.P).2.two_le
  have hx : 1 < artinGaloisDef_1158 g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨h_ne_zero_hyp_1812, h_step_hyp_45546, -⟩ := core_arithmetic_le_lem_6390 hP2 hx
  set G := coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) with hG
  have val_fld_2938 : (1 : ℝ) ≤ G := hx.le.trans h_ne_zero_hyp_1812
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G := by linarith
  have h_step_hyp_18880 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((artinGaloisDef_310 p : ℕ) : ℝ) * artinGaloisDef_1158 g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans h_step_hyp_44922) le_rfl (by unfold artinGaloisDef_1158; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(ConvexMeasureNs1648.log_le_lem_292 sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have core_arithmetic_mem_lem_832 : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have h_step_hyp_50158 : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul h_step_hyp_38314 h_le_hyp_13302 h_ne_zero_hyp_1696.le hB0.le
    nlinarith
  have h_le_hyp_8702 : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr h_ne_zero_hyp_1696.le).trans hτ
  refine ⟨?_, ?_⟩
  · have h_lt_hyp_628 : absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α) =
        coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n := by
      have core_arithmetic_le_lem_1142 : sc.n ≠ 0 := by have := sc.core_arithmetic_le_lem_838; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [artinGaloisDef_1122, core_arithmetic_le_lem_1142, absDef_88, hm]
    rw [h_lt_hyp_628]
    have hb := (core_arithmetic_le_lem_444 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n).2
    simp only [coreArithmeticDef_696, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set MatrixLinearNs1202 : ℝ := (coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n : ℝ) with h_step_hyp_58700
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ h_ne_zero_hyp_1506.le h_step_hyp_18880 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ val_fld_2938 (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have h_eq_hyp_322 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul h_step_hyp_50158 h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) core_arithmetic_mem_lem_832]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have h_step_hyp_2014 : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ MatrixLinearNs1202 := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ MatrixLinearNs1202 * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((IsCoreArithmeticLePred362 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [IsCoreArithmeticLePred362, coreArithmeticDef_696, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (MatrixLinearNs1202 / 4) := mul_le_mul hτ (by linarith) (by positivity) h_le_hyp_8702
      _ = U.sc₂.τ * MatrixLinearNs1202 / 4 := by ring
  · rw [U.prop_fld_1346 p hp, ← hG]
    have h_eq_hyp_322 : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul h_step_hyp_50158 h_step_hyp_18880 h_ne_zero_hyp_1506.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) h_le_hyp_8702
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem artin_galois_le_lem_2208 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps,
      (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.artin_galois_le_lem_1846; positivity
  linarith [ArtinGaloisNs1620.card_le_lem_908 h]

open Classical in
theorem artin_galois_le_lem_90 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292;
      norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.prop_fld_1292
  obtain ⟨-, h_finrank_le_hyp_116⟩ := ArtinGaloisNs1620.card_le_lem_50 h
  obtain ⟨⟨-, hn₂, -, h_eq_hyp_428, -⟩, -⟩ := U.inner
  have hX : MatrixLinearNs1134 (fun t γ => U.lv.prop_fld_274 γ t) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun t γ => U.lv.prop_fld_274 γ t) (E' := fun t α => V α t) U.lv.val_fld_5478
  have hγ : ∀ γ, MatrixLinearNs1134 (U.lv.prop_fld_274 γ) := (convex_measure_iff_lem_316.mp hX).1
  rw [(WittSubspaceNs138.ConvexMeasureNs1988.artin_galois_eq_lem_5960 U.lv.Λ U.lv.prop_fld_274 hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  obtain ⟨-, h_eq_hyp_1020, -⟩ := ConvexMeasureNs1648.log_le_lem_292 sc
  have h_le_hyp_15378 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.log_le_fld_60 h_le_hyp_15378 (by linarith)
    nlinarith
  calc ∑ γ, norm_integral_eq_of_measurable_lem (U.lv.Λ.part γ (U.lv.prop_fld_274 γ)) ^ 2 ≤ ∑ h_sum_hyp_148 : ArtinGaloisStruct538 κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.finrank_abs_zmod_eq_lem γ (U.lv.prop_fld_274 γ) (hγ γ)
        rw [hn₂, h_eq_hyp_428] at this
        linarith
    _ = (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := ArtinGaloisNs1620.card_le_lem_908 h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
