module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodEq258
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart68
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisInjPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisInj
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists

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

theorem artin_galois_le_lem_314 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      K.IsArtinGaloisPropPred120 AlgebraicNumbers a → (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (pos scheme_eq_lem_284 : κ → ν), Function.Injective pos → Function.Injective scheme_eq_lem_284 → (∀ α β, pos α ≠ scheme_eq_lem_284 β) →
      (∀ α, Λ.part (scheme_eq_lem_284 α) = 0) →
    ∀ s : ℕ, artinGaloisDef_310 p ∣ s → (∀ α, s ∣ AlgebraicNumbers (pos α) ∧ s ∣ AlgebraicNumbers (scheme_eq_lem_284 α)) →
    ∀ (hpos : ∀ α, K.IsLogCardNeZeroPred2 (AlgebraicNumbers (pos α))) (hft : ∀ α, K.IsLogCardNeZeroPred2 (AlgebraicNumbers (scheme_eq_lem_284 α))),
      (∀ α, K.IsLogCardNeZeroPred2 (AlgebraicNumbers (pos α) / s)) → (∀ α, ((AlgebraicNumbers (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * AlgebraicNumbers (scheme_eq_lem_284 α)) →
      (∀ α, (AlgebraicNumbers (scheme_eq_lem_284 α) : ℝ) * K.Γ ≤ AlgebraicNumbers (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * AlgebraicNumbers (pos α) / 4) →
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) fun α => X (scheme_eq_lem_284 α))) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) fun α => X (pos α)))
                 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) := by
  obtain ⟨c₂, hc₂⟩ := ArtinGaloisNs2280.artin_galois_le_lem_1418 hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ _ _ _ X hX _ pos scheme_eq_lem_284 h_lt_hyp_1396 h_finite_hyp_82 hdisj witt_subspace_eq_zero_lem_174 s hPs
    hs hpos hft h_step_hyp_62912 h_step_hyp_10156 h_step_hyp_27390 ω _ W h_le_hyp_4652 h_step_hyp_52650 _
  haveI : ∀ α, NeZero (AlgebraicNumbers (pos α) / s) := fun α => ⟨(h_step_hyp_62912 α).1⟩
  obtain ⟨X₀, Z, h_step_hyp_40824, h_step_hyp_25562, h_step_hyp_16344, hpr⟩ := ArtinGaloisNs2280.artin_galois_prop_of_inj_lem_30 w AlgebraicNumbers X pos scheme_eq_lem_284 h_lt_hyp_1396 h_finite_hyp_82 hdisj s hs ω W h_le_hyp_4652 h_step_hyp_52650
  have hconj := ArtinGaloisNs2280.artin_galois_prop_of_inj_lem_32 K Λ X hX scheme_eq_lem_284 h_finite_hyp_82 witt_subspace_eq_zero_lem_174 hft X₀ h_step_hyp_40824
  have hshift := ArtinGaloisNs2280.artin_galois_prop_of_inj_lem_20 K Λ X pos h_lt_hyp_1396 hpos ω W h_le_hyp_4652
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have h_step_hyp_49668 : ∀ α, AlgebraicNumbers (pos α) / s * K.Γ ≤ 2 * AlgebraicNumbers (scheme_eq_lem_284 α) := fun α => by exact_mod_cast h_step_hyp_10156 α
  have hT : sc.T = val_fld_3224 ^ 30 := K.T_eq
  have h_le_hyp_8404 : (100 : ℝ) ≤ val_fld_3224 := K.prop_fld_1224
  have h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ := K.exp_eventually_lem_18.1.1.2
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := K.exp_eventually_lem_18.1.2.2.2.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have hP2 : 2 ≤ artinGaloisDef_310 p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ val_fld_3224 := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.abs_eq_zero_lem_264]
  have hΓ : (g.β * val_fld_3224) ^ 3 ≤ (K.Γ : ℝ) := K.val_fld_6442
  have hτ : ∀ α, Fintype.card w.D * (AlgebraicNumbers (scheme_eq_lem_284 α) : ℝ) / AlgebraicNumbers (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < AlgebraicNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_ne_zero_hyp_1426 : (0 : ℝ) ≤ AlgebraicNumbers (scheme_eq_lem_284 α) := by positivity
    rw [div_le_iff₀ hq]
    have h_mem_hyp_3552 : g.β * val_fld_3224 ≥ 100 := by nlinarith
    have h_step_hyp_36490 : (g.β * val_fld_3224) ^ 3 ≥ 4 * g.β * val_fld_3224 := by
      have : (g.β * val_fld_3224) ^ 3 = (g.β * val_fld_3224) * (g.β * val_fld_3224) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < val_fld_3224)]
    have hτ' : 4 * val_fld_3224 ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * val_fld_3224) = 4 * val_fld_3224 := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * val_fld_3224) ≤ sc.τ * K.Γ :=
        mul_le_mul h_mem_hyp_2884 (h_step_hyp_36490.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have h_eq_hyp_322 := h_step_hyp_27390 α
    have h_le_hyp_8702 : 0 ≤ sc.τ := le_trans (by positivity) h_mem_hyp_2884
    nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_322 h_le_hyp_8702, mul_le_mul_of_nonneg_right hd h_ne_zero_hyp_1426]
  have h_not_hyp_156 : ∀ α, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (ArtinGaloisNs2280.artinGaloisDef_1612 w X pos W α) o ≠
      w.artinGaloisDef_1058 1 (X₀ α) o + (s : 𝓞 L) * w.artinGaloisDef_1058 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) (ArtinGaloisNs2280.artinGaloisDef_1612 w X pos W)))
      (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g val_fld_3224 σ p κ K (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (fun α => AlgebraicNumbers (pos α)) hft hpos X₀
        (ArtinGaloisNs2280.artinGaloisDef_1612 w X pos W) (fun α => AlgebraicNumbers (pos α) / s) Z h_step_hyp_62912 h_step_hyp_49668 h_step_hyp_25562 h_step_hyp_16344 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g val_fld_3224 σ p κ K (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (fun α => AlgebraicNumbers (pos α)) hft hpos X₀
        (ArtinGaloisNs2280.artinGaloisDef_1612 w X pos W) (fun α => AlgebraicNumbers (pos α) / s) Z h_step_hyp_62912 h_step_hyp_49668 h_step_hyp_25562 h_step_hyp_16344 (s : 𝓞 L) ?_ ?_ h_not_hyp_156
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (PrimeZmodPrimeStruct p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ AlgebraicNumbers (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ AlgebraicNumbers (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have h_log_hyp_70 : Real.log (AlgebraicNumbers (pos α₁)) ≤ val_fld_3224 := by
          have h0 : 0 ≤ Real.log (AlgebraicNumbers (pos α₁)) := Real.log_nonneg polynomial_rings_eq_lem_774
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * AlgebraicNumbers (pos α₁) := by
          have : (s : ℝ) ≤ AlgebraicNumbers (pos α₁) := by exact_mod_cast hsq
          linarith
        have h_lt_hyp_2276 : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * AlgebraicNumbers (pos α₁)) :=
              Real.log_le_log h_lt_hyp_2276 hle
          _ = Real.log 2 + Real.log (AlgebraicNumbers (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + val_fld_3224 := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have h_eq_hyp_4608 : (val_fld_3224 ^ 30) ^ 2 = val_fld_3224 ^ 60 := by ring
              rw [hT, h_eq_hyp_4608]
              have : val_fld_3224 ≤ val_fld_3224 ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + val_fld_3224 ≤ val_fld_3224 ^ 2 := by nlinarith
              have : val_fld_3224 ^ 2 ≤ val_fld_3224 ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, convex_measure_eq_lem_500 _ (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X))]
  have hab := abs_le_lem_896 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (scheme_eq_lem_284 α)) (K.artin_galois_prop_lem_2710 hft) X₀))
    (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) (ArtinGaloisNs2280.artinGaloisDef_1612 w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
