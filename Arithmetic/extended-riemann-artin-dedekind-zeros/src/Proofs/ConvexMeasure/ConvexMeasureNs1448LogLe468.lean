module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs2040ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1310LogCardEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1672LogAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem log_le_lem_468 (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.ConvexMeasureNs1206 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : towerBound → ZMod (q' α)), MatrixLinearNs1134 X →
        |norm_integral_eq_of_measurable_lem ((ζ' α h).Y X) ^ 2 - sumIntegralDef sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : towerBound → ∀ k : σ × Fin N, ZMod (q k.1), MatrixLinearNs1134 X → w.ConvexMeasureNs14 (y.Y X) R D o ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) X)) →
    ∀ (CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (CoreArithmeticNs3504 α)], (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (CoreArithmeticNs3504 α) P) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : towerBound → PolynomialRingsNs50 N ch q CoreArithmeticNs3504) (Z : towerBound → ArtinGaloisNs1492 N ch q q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C Z) →
      w.ConvexMeasureNs14 (absDef_484 Z (pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs2040.log_card_le_lem_148 hH
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs1672.convex_measure_le_lem_1878
  refine ⟨max coreArithmeticDef_2748 artinGaloisDef_92, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr J M hM1 hM2 hM3 ch q' _ h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' y R D o ε hy hR1
    h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2 m Q A hm hQ h_step_hyp_55370 hL hA' hprim CoreArithmeticNs3504 _ h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  by_cases hσ : Fintype.card σ = 0
  · exact ConvexMeasureNs1310.log_card_eq_zero_lem_2 c w hw sc g S z hmid σ N a q Ω hfr hσ J M hM1 hM2 hM3 ch q' h_le_hyp_10924 h_step_hyp_26940 ζ'
      hζ' y R D o ε hy hR1 h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2 m Q A hm hQ h_step_hyp_55370 hL hA' hprim CoreArithmeticNs3504 h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  obtain ⟨R₁, D₁, hR₁, hR₁', h_le_hyp_11480, h_mem_hyp_764, hap⟩ := hA c (le_of_max_le_left hc) w hw sc g S z hmid σ N a q Ω hfr
    (Nat.pos_of_ne_zero hσ) J M hM1 hM2 hM3 ch q' h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' y R D o ε hy hR1 h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2
    m Q A hm hQ h_step_hyp_55370 hL hA' hprim CoreArithmeticNs3504 h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  have hS : (1 : ℝ) ≤ S := by linarith [hmid.prop_fld_696, hmid.core_arithmetic_le_lem_4808]
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS) hfr.convex_measure_le_lem_1188
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hσ
  have h_step_hyp_27176 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hP := hB c (le_of_max_le_right hc) w sc g S z hmid ((Fintype.card σ * N : ℕ) : ℝ) h_step_hyp_27176 Z h_eq_hyp_8466.snd _ R₁ D₁ _ hap hR₁ h_le_hyp_11480
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 / (2 * sc.T) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have coreArithmeticDef_2274 : ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) := by
    ring
  refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ hP ?_ ?_ (le_of_eq (by ring))
  · linarith
  · linarith

end ArtinDedekindLSeries.ConvexMeasureNs1448
