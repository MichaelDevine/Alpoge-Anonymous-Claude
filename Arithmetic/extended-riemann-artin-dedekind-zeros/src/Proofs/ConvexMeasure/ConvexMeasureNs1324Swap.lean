module

public import Proofs.ConvexMeasure.ConvexMeasureUnit
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1324

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

theorem swap (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      D.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) →
    ∃ D' : ConvexMeasureNs2026.Data2 w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.ConvexMeasureReductionNs2 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨h_step_hyp_55408, h_step_hyp_42924⟩ := ConvexMeasureNs2110.convex_measure_le_lem_70 hS c₁
  refine ⟨max h_step_hyp_55408 (max c₁ 30), ?_⟩
  intro c hc w sc g h_step_hyp_6722 h_cont_hyp_150 Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ MatrixLinearNs1188 hCS J k ν hk hν σ' hσ' hi h_step_hyp_14258 hhi R
    hR1 h_step_hyp_51218 h_le_hyp_668 B' Z h_step_hyp_11636 D h_le_hyp_866 hDz h_step_hyp_5416
  have hc1 : h_step_hyp_55408 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_15128 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_le_hyp_1580 : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_6722.2.2.2.1
  have h_le_hyp_3402 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ h_cont_hyp_150
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have h_le_hyp_2912 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ val_fld_5822 h_le_hyp_15128) (le_trans h_le_hyp_3402 (le_self_pow₀ val_fld_2938 (by norm_num)))
  have h_le_hyp_14986 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ val_fld_5822 h_le_hyp_1580) h_le_hyp_3402
  have h_le_hyp_10586 : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_2912
  have h_le_hyp_1724 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have h_le_hyp_1830 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_15200 : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_2938)
  have h_step_hyp_19836 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have h_le_hyp_7310 : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have h_le_hyp_6834 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ hi := le_trans h_le_hyp_7310 h_step_hyp_14258
  have h_le_hyp_2642 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have h_step_hyp_642 : (k : ℝ) ≤ sc.G := le_trans hk (le_trans h_step_hyp_19836 h_step_hyp_47444)
  have h_le_hyp_4526 : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul h_step_hyp_642 h_le_hyp_2642 h_le_hyp_7310 (by linarith)
      _ = sc.G ^ 3 := by ring
  have h_le_hyp_4752 : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ matrix_linear_eq_zero_lem_1390
  obtain ⟨h_step_hyp_13554, h_step_hyp_21332, h_step_hyp_62732⟩ := convex_measure_iff_lem_102.mp h_step_hyp_11636
  have hfo : ∀ {M : σ → ℕ} (V : towerBound → Box M), IsConvexMeasureEqPred184 (IsZmodEqPred16 e V) V := fun V ω ω' h => by
    show (fun x => V ω (IsZmodEqPred30 e x)) = (fun x => V ω' (IsZmodEqPred30 e x))
    rw [h]
  have hind : Indep (IsZmodEqPred16 e Z) (IsZmodEqPred16 e B') := h_step_hyp_62732.symm.mono (hfo Z) (hfo B')
  have h_card_hyp_140 : Fintype.card (Pl ⊕ h_step_hyp_49496) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have h_step_hyp_5906 : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : towerBound → Box M, Loc V → H (IsZmodEqPred16 e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (IsZmodEqPred16 e V) := hV.convex_measure_eq_lem_7476 (hfo V)
    refine le_trans (AnalyticZeroFree.log_card_sum_le_lem_20 hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have diff_on_diff_exists_lem_8 : ∀ x : Pl ⊕ h_step_hyp_49496, Real.log (M (IsZmodEqPred30 e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => diff_on_diff_exists_lem_8 x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_ne_zero_hyp_1604 : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_card_hyp_140
      linarith
    have val_fld_2864 : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ h_step_hyp_49496) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right h_ne_zero_hyp_1604 val_fld_2864
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_log_le_hyp_632 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_ne_zero_hyp_118 : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.prop_fld_278 α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right val_fld_4070.le (one_le_pow₀ val_fld_5822)
      linarith
    exact le_trans (Real.log_le_log val_fld_4070 h_ne_zero_hyp_118) (hCS.log_fld_2 α)
  obtain ⟨hsum, h_step_hyp_40702⟩ := ConvexMeasureNs2110.convex_measure_eq_lem_3004 w (IsZmodEqPred16 e Z) (IsZmodEqPred16 e B') hind.1 hind.2.1 hind hT h_le_hyp_14986
    (h_step_hyp_5906 h_log_le_hyp_632 Z h_step_hyp_21332.1) (h_step_hyp_5906 hCS.log_fld_2 B' h_step_hyp_13554.1) hi.toNNReal (by rw [hti]; exact h_le_hyp_4752)
  have h_mem_hyp_2112 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right matrix_linear_eq_zero_lem_1390 h_le_hyp_15200
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) matrix_linear_eq_zero_lem_1390
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul h_le_hyp_6834 (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) h_le_hyp_7310
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have h_eq_hyp_5236 : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨core_arithmetic_eq_of_matrix_lem_184, h_step_hyp_20290, h_step_hyp_45558, h_step_hyp_61342, h_step_hyp_45508, h_step_hyp_3368⟩ := ConvexMeasureNs2110.core_arithmetic_eq_of_zmod_lem_208 h_step_hyp_40702 h_eq_hyp_5236 h_mem_hyp_2112
  rw [hti] at h_step_hyp_61342 h_step_hyp_45508 h_step_hyp_3368
  rw [← hsum] at h_step_hyp_45508 h_step_hyp_3368
  have h_step_hyp_23680 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right h_le_hyp_7310 val_fld_2790
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right h_le_hyp_7310 h_le_hyp_1830
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, ConvexMeasureNs2026.ConvexMeasureNs836 z R ∧ w.A.ConvexMeasureReductionNs2 z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have h_step_hyp_56674 := h_step_hyp_42924 c hc1 w sc g h_step_hyp_6722 h_cont_hyp_150 e st m l L q₀ N Q MatrixLinearNs1188 hCS J (ν u) (hν u) (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
    obtain ⟨z, hzI, h_step_hyp_12176, h_step_hyp_12788, h_diff_hyp_86, h_coeff_ne_hyp⟩ := ConvexMeasureNs2110.core_arithmetic_eq_of_zmod_lem_208 h_step_hyp_56674 hσ' h_step_hyp_23680
    refine ⟨z, hzI, h_step_hyp_12176, ?_, h_diff_hyp_86, ?_⟩
    · exact le_trans h_step_hyp_12788 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) h_le_hyp_1724
      linarith
  choose schemesCurvesDef_654 hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) core_arithmetic_eq_of_matrix_lem_184 schemesCurvesDef_654 v with hz'
  have h_log_height_finrank_le_hyp : z' (Fin.last k) = core_arithmetic_eq_of_matrix_lem_184 := by simp [hz']
  have deriv_card_coeff_prop_lem : ∀ u : Fin k, z' u.castSucc = schemesCurvesDef_654 u := fun u => by simp [hz']
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z' v) (D.R v) := by
    intro v
    rw [h_le_hyp_866 v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [h_log_height_finrank_le_hyp]; exact h_step_hyp_20290
    · rw [deriv_card_coeff_prop_lem]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.IsMatrixLePred24, z', D.R, hint⟩, rfl, h_le_hyp_866, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.ConvexMeasureReductionNs2 (z' (Fin.last k))
      rw [h_log_height_finrank_le_hyp]; exact h_step_hyp_45558
    · show w.A.ConvexMeasureReductionNs2 (z' u.castSucc)
      rw [deriv_card_coeff_prop_lem]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [h_log_height_finrank_le_hyp]
      exact le_trans h_step_hyp_61342 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [deriv_card_coeff_prop_lem]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [deriv_card_coeff_prop_lem]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [h_log_height_finrank_le_hyp]
    have h := mul_le_mul_of_nonneg_left h_le_hyp_10586 matrix_linear_eq_zero_lem_1390
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [h_log_height_finrank_le_hyp, h_step_hyp_5416, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left h_le_hyp_10586 matrix_linear_eq_zero_lem_1390
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) h_le_hyp_1724
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [deriv_card_coeff_prop_lem]; exact (hzf u).2.2.2.2

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1324
