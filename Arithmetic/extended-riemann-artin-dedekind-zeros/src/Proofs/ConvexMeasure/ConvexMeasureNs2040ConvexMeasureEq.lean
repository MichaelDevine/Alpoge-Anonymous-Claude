module
public import Proofs.ConvexMeasure.ConvexMeasureNs1448PolynomialRingsNs50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeInjLe
public import Proofs.ConvexMeasure.ConvexMeasureNs508ConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1816CardLeLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1020ArtinGalois2486
public import Proofs.ConvexMeasure.ConvexMeasureNs376ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs2848LogSqrt
public import Proofs.ConvexMeasure.ConvexMeasureNs888ExpEq84
public import Proofs.ConvexMeasure.ConvexMeasureNs598SqrtAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs2040

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

theorem convex_measure_eq_of_zmod_lem_408 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' CoreArithmeticNs3504 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (CoreArithmeticNs3504 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    MatrixLinearNs1134 (fun ω k => zmodZmodDef_180 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_eq_lem_4042 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodZmodDef_180 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodZmodDef_180]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact convex_measure_eq_lem_4390 h1

theorem convex_measure_exists_lem_106 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : 0 ≤ sumIntegralDef_12 n a :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ => NNReal.coe_nonneg _

theorem log_card_le_lem_148 (hH : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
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
      ∃ R₁ D₁ : ℝ, R₁ ≤ 4 * sc.T ^ 2 ∧
        R₁ + 1 ≤ 2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
        D₁ ≤ 2 * g.β * sc.T ∧
        D₁ ≤ D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) ∧
        w.ConvexMeasureNs14 (pre N ch q q' CoreArithmeticNs3504 y (S ^ 10).toNNReal C Z) R₁ D₁ (o + 1 / sc.T) := by
  obtain ⟨CoreArithmeticNs2082, val_fld_4704, h_step_hyp_34162⟩ := log_prime_sum_eq_zero_lem
  obtain ⟨artinGaloisDef_324, hI⟩ := ConvexMeasureNs1020.log_le_lem_1370 hH
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs376.prime_inj_le_lem hH
  obtain ⟨cN, h_step_hyp_52294⟩ := CoreArithmeticNs2848.sqrt_card_le_lem CoreArithmeticNs2082 val_fld_4704
  refine ⟨max (max (max artinGaloisDef_324 artinGaloisDef_92) cN) 2, ?_⟩
  intro c hc w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' y R D o ε hy
    hR1 h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2 m Q A hm hQ h_step_hyp_55370 hL hA' hprim CoreArithmeticNs3504 _ h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  have h_mem_hyp_3966 : artinGaloisDef_324 ≤ c := by omega
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ c := by omega
  have h_le_hyp_2026 : cN ≤ c := by omega
  have norm_le_lem_26 : 2 ≤ c := by omega
  have hz : (100 : ℝ) ≤ z := hmid.prop_fld_696
  have hS1 : (1 : ℝ) ≤ S := by linarith [hmid.core_arithmetic_le_lem_4808]
  have h_le_hyp_10120 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hfr.convex_measure_le_lem_1188
  have hcs : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ
  have h_ne_zero_hyp_806 : (1 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h_card_le_hyp_168 : (1 : ℝ) ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by nlinarith
  have h_sqrt_card_le_hyp_2 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have := Real.sqrt_le_sqrt h_card_le_hyp_168
    rwa [Real.sqrt_one] at this
  have hρ : ((S ^ 10).toNNReal : ℝ) = S ^ 10 := Real.coe_toNNReal _ (by positivity)
  have h_le_hyp_1684 : 0 ≤ expDef_66 sc g := by
    unfold expDef_66
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.val_fld_5168.le) (Real.exp_pos _).le
  have ht : ((expDef_66 sc g).toNNReal : ℝ) = expDef_66 sc g := Real.coe_toNNReal _ h_le_hyp_1684
  obtain ⟨X₁, E, X', hU, hrm, -, -, -⟩ := witt_subspace_ne_zero_of_prime_spectrum_ideal_lem N ch q q' CoreArithmeticNs3504 w C Z h_eq_hyp_8466
  have h_step_hyp_14060 : MatrixLinearNs1134 (fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) := by
    have e : (fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) = fun ω k => zmodZmodDef_180 ch X₁ E X' k ω := by
      funext ω k
      exact hrm k ω
    rw [e]
    exact convex_measure_eq_of_zmod_lem_408 ch X₁ E X' hU
  obtain ⟨hyA, h_step_hyp_37684⟩ := hy _ h_step_hyp_14060
  have hC : MatrixLinearNs1134 C := h_eq_hyp_8466.computable_eq_lem_10
  have h_step_hyp_59074 : PlacedTensorLiouville.MatrixLinearNs370.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) :=
    ConvexMeasureNs1816.card_le_of_log_prime_lem N ch q CoreArithmeticNs3504 (by linarith) hfr.log_le_fld_12 Q A h_le_hyp_12796 hL C hC
  have hnx : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ^ 2 ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
    rw [convex_measure_eq_lem_5852 hC.1]
    exact h_step_hyp_59074
  have h_step_hyp_45944 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hnx)
  have h4 : (1 : ℝ) ≤ 4 * sc.T * S ^ 10 := by nlinarith
  have hδ1 : 1 / (4 * sc.T * S ^ 10) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h4
  obtain ⟨yr, hyr, hdr, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hC.1 h_sqrt_card_le_hyp_2 (by positivity) hδ1
    (by rw [Real.sq_sqrt (by linarith)]; exact h_step_hyp_59074)
  have h_step_hyp_56674 : w.ConvexMeasureNs14 ((S ^ 10).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C)
      (CoreArithmeticNs2848.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
      (CoreArithmeticNs2848.sqrtDef_14 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) (1 / (4 * sc.T)) := by
    have h0 : w.ConvexMeasureNs14 ((S ^ 10).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C)
        (((S ^ 10).toNNReal : ℝ) * (20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
          (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10))))))
        (((S ^ 10).toNNReal : ℝ) * (2000 * (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 1)))
        (((S ^ 10).toNNReal : ℝ) * (1 / (4 * sc.T * S ^ 10))) :=
      ⟨(S ^ 10).toNNReal • yr, IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hyr _, by
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact mul_le_mul_of_nonneg_left hdr (NNReal.coe_nonneg _)⟩
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ h0 ?_ ?_ ?_
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      exact le_of_eq rfl
    · rw [hρ]
      apply le_of_eq
      field_simp
  have h_card_le_hyp_154 : (1 : ℝ) ≤ CoreArithmeticNs2848.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    unfold CoreArithmeticNs2848.logSqrtDef
    have h_step_hyp_24144 : (1 : ℝ) ≤ Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)) := by
      rw [one_div, div_inv_eq_mul]
      exact one_le_mul_of_one_le_of_one_le h_sqrt_card_le_hyp_2 h4
    have hl := Real.log_nonneg h_step_hyp_24144
    have h1 := mul_le_mul h_sqrt_card_le_hyp_2 (by linarith : (1 : ℝ) ≤ 1 + Real.log
      (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) zero_le_one (by positivity)
    have h2 : (1 : ℝ) ≤ 20 * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) *
        (1 + Real.log (Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) / (1 / (4 * sc.T * S ^ 10)))) := by
      linarith
    exact one_le_mul_of_one_le_of_one_le h_le_hyp_10120 h2
  have h_le_hyp_10326 : (1 : ℝ≥0) ≤ (S ^ 10).toNNReal := by
    have : (1 : ℝ) ≤ ((S ^ 10).toNNReal : ℝ) := by rw [hρ]; exact h_le_hyp_10120
    exact_mod_cast this
  have h_le_hyp_14966 : o ≤ 1 := h_step_hyp_43854.trans (inv_le_one_of_one_le₀ h_le_hyp_10120)
  have h_eq_hyp_4546 := h_step_hyp_34162 w (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) R D o
    (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))
    (CoreArithmeticNs2848.logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)))
    (CoreArithmeticNs2848.sqrtDef_14 S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) sc.T (S ^ 10).toNNReal
    (expDef_66 sc g).toNNReal (Finset.univ.image Q)
    (fun P => w.IsZmodPrimeEqPred P (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
      ((expDef_66 sc g).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C))
    (y.mean _ h_step_hyp_14060) hyA (core_arithmetic_eq_lem_18084 hC.1) hnx h_step_hyp_56674 hR1 h_card_le_hyp_168 h_card_le_hyp_154
    (by unfold CoreArithmeticNs2848.sqrtDef_14; positivity) hT h_le_hyp_1830 h_le_hyp_14966 h_le_hyp_10326 (fun P _ => le_rfl)
  have h_eq_hyp_1612 : ∑ P ∈ Finset.univ.image Q, Real.log P = ∑ j, Real.log (Q j) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_sum_hyp_226 : ∑ P ∈ Finset.univ.image Q, Real.log P * w.IsZmodPrimeEqPred P (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
        ((expDef_66 sc g).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) =
      ∑ j, Real.log (Q j) * w.IsZmodPrimeEqPred (Q j) (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
        ((expDef_66 sc g).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) :=
    Finset.sum_image fun i _ j _ h => hQ h
  have h_log_hyp_64 : ∀ j, 0 ≤ Real.log (Q j) := fun j => Real.log_nonneg (by
    have := (Q j).prop.two_le
    exact_mod_cast (by omega : 1 ≤ (Q j : ℕ)))
  have h_coeff_hyp_82 := hB c h_eq_hyp_5226 w hw sc g S z hmid σ N a q Ω hfr J ch q' m Q A hQ h_step_hyp_55370 hA' hprim CoreArithmeticNs3504 h_le_hyp_12796 h_le_hyp_14392 C Z h_eq_hyp_8466
    (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) ε (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) prop_fld_734 h_step_hyp_37684 hnx
  have h_log_sum_hyp_4 : N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α) -
      (∑ j, Real.log (Q j)) * (2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        expDef_66 sc g * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ))) ≤
      ∑ j, Real.log (Q j) * w.IsZmodPrimeEqPred (Q j) (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
        ((expDef_66 sc g).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (h_coeff_hyp_82 j) (h_log_hyp_64 j)
    linarith
  have hIp := hI c h_mem_hyp_3966 w hw sc g S z hmid σ N a q Ω hfr J M hM1 hM2 hM3 ch q' h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' m Q A hm hQ h_step_hyp_55370 hL
    hA' CoreArithmeticNs3504 h_le_hyp_12796 hcop h_le_hyp_14392 C Z h_eq_hyp_8466
  have h_step_hyp_62574 : tensorLiouvilleDef_126 (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) ≤
      100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) *
        Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) := by
    have hd := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_66 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C) (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
      (w.zmodDef_132 N J fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C)] at hd
    have hm := mul_le_mul h_step_hyp_45944 h_step_hyp_37684 dist_nonneg (Real.sqrt_nonneg _)
    linarith
  have h_mem_hyp_3330 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : g.K * g.η ≤ 1 := by linarith [hmid.exp_le_of_log_lem_10]
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ ≤ z := by linarith [hmid.inj_le_lem_42]
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
      hmid.exp_eventually_lem_18.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 norm_le_lem_26))
    calc 100 * sc.e * sc.T ≤ 100 * (sc.T ^ 2)⁻¹ * sc.T := by gcongr
      _ = 100 / sc.T := by field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hT
  have h_eq_hyp_3608 := ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs888.card_le_lem_100 w (fun k : σ × Fin N => J k.1) (fun k => hfr.tiles k.1) h_mem_hyp_3330 he
    (fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) h_step_hyp_14060
  rw [Fintype.card_prod, Fintype.card_fin] at h_eq_hyp_3608
  have h_step_hyp_32994 : norm_integral_eq_of_measurable_lem (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) ≤
      Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) + ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    have h1 := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs598.convex_measure_le_lem_2176 (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
      (w.zmodDef_132 N J fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)
    have h2 : norm_integral_eq_of_measurable_lem (w.zmodDef_132 N J fun k ω => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) ≤
        Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) := by
      exact h_eq_hyp_3608
    linarith
  obtain ⟨h_step_hyp_53540, hRS, h_step_hyp_7230, h_step_hyp_24056⟩ := h_step_hyp_52294 c h_le_hyp_2026 sc g S z hmid σ N a q Ω hfr hσ R D o ε (∑ j, Real.log (Q j))
    (N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sumIntegralDef_12 sc.n (a α))
    (tensorLiouvilleDef_126 (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 C))
    (norm_integral_eq_of_measurable_lem (y.Y fun ω k => zmodZmodDef_8 N ch q q' CoreArithmeticNs3504 (C ω, Z ω) k)) hR1 h_le_hyp_668 hD1 val_fld_5152 h_le_hyp_1830 h_step_hyp_43854 prop_fld_734 hε2
    (Finset.sum_nonneg fun j _ => h_log_hyp_64 j) hL
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (h_log_hyp_64 j) (Finset.sum_nonneg fun α _ => convex_measure_exists_lem_106 _ _)))
    h_step_hyp_62574 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_step_hyp_32994
  refine ⟨_, _, h_step_hyp_53540, hRS, h_step_hyp_7230, h_step_hyp_24056, ?_⟩
  refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs14.mono _ h_eq_hyp_4546 le_rfl ?_ le_rfl
  rw [h_eq_hyp_1612, h_sum_hyp_226, hρ, ht]
  unfold CoreArithmeticNs2848.wittSubspaceDef_406
  linarith [h_log_sum_hyp_4]

end ArtinDedekindLSeries.ConvexMeasureNs1448.ConvexMeasureNs2040
