module

public import Proofs.CoreArithmetic.CoreArithmeticNs436MatrixLinearNs104
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.CombinatoricsGraph.CoreArithmeticNs436CombinatoricsGraph344
public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticStruct188
public import Proofs.CoreArithmetic.CoreArithmeticNs436LogLe94
public import Proofs.CombinatoricsGraph.CoreArithmeticNs436LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs436ZmodEqBij
public import Proofs.CoreArithmetic.CoreArithmeticNs436LogSqrtCard
public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs3578CoreArithmetic1704
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs4016CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1030CoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem card_prop_lem_42 {ce c : ℕ} {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {n m r : ℕ} {σ : Type} [Fintype σ]
    {N' eq eq₂ q₃ : ℕ} {k₀ : ℤ} {a b : σ → AbelianHeightsNs136} {D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ}
    (H : MatrixLinearNs104 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em) :
    CoreArithmeticStruct188 ce c Θ B x sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq (coreArithmeticDef_1222 a) (combinatoricsGraphDef_390 σ eq eq₂) U := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_13280 : ((2 : ℝ) ^ eq₂) ≤ 2 ^ eq :=
    le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) H.val_fld_1820
  have hle : eq₂ ≤ eq := by
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hc
    linarith
  refine ⟨H.prime_val_lt_lem_2, H.n_eq, H.step, ⟨Sum.inl H.nonempty.some⟩, ?_, H.convex_measure_le_lem_1188, H.exp_le_lem_612, H.combinatorics_graph_le_lem_680, ?_, ?_, ?_, H.log_le_fld_12, H.prop_fld_1824, H.log_fld, H.combinatorics_graph_le_lem_2790⟩
  · rw [Fintype.card_sum]
    push_cast
    linarith [H.step.names]
  · rintro (α | α)
    · exact CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_9228 (H.core_arithmetic_le_lem_1480 α) _
    · exact CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_20344 (H.core_arithmetic_le_lem_1480 α) _
  · rintro (α | α)
    · exact hle
    · exact le_rfl
  · rintro (α | α)
    · exact H.val_fld_3722
    · exact H.val_fld_3722.trans h_step_hyp_13280

theorem log_prop_lem_18 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ → AbelianHeightsNs136) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    CoreArithmeticStruct398 w sc h η σ (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048
      em →
    Nonempty (CoreArithmeticStruct356 w sc h η (σ × Fin N') (2 ^ eq₂) q₃ (fun α => coreArithmeticDef_1882 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, AbelianHeightsNs136.wt (coreArithmeticDef_464 (a α) (1 / 2)) η m 0 (logDef_38 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')))
      (C * e + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9)
      (δ₁ + ConvexMeasureNs1482.tendstoDef sc 9) CoreArithmeticNs3798 (C * N' * (h_step_hyp_51048 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨c₀, h_le_hyp_866⟩ := CutOutInWeight.log_le_lem_1382 hH
  obtain ⟨h_step_hyp_24850, h_le_hyp_14146⟩ := log_exists_lem_58 c₀
  obtain ⟨h_step_hyp_33594, h_step_hyp_51740⟩ := log_le_lem_94 hH c₀
  obtain ⟨h_step_hyp_27076, C, val_fld_1540, -, h_eq_hyp_1912⟩ := log_card_le_lem_254 c₀ 2
  refine ⟨h_step_hyp_24850 + h_step_hyp_33594 + h_step_hyp_27076, C, by linarith, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_le_hyp_14146 ce (by omega)
  obtain ⟨c₂, matrix_eq_zero_lem_168⟩ := h_step_hyp_51740 ce (by omega)
  obtain ⟨c₄, hN⟩ := h_eq_hyp_1912 ce (by omega)
  refine ⟨c₁ + c₂ + c₄, ?_⟩
  intro Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H s
  have ConvexMeasureNs2026 := card_prop_lem_42 H
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hh : 0 < h := lt_of_lt_of_le (by positivity) H.prime_val_lt_lem_2.prop_fld_1688
  have hη : 0 < η := H.val_fld_6058
  have val_fld_128 : η ≤ 1 / 50 := H.prop_fld_1322.trans (by norm_num)
  have hβ : (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β = h := by simp [ConvexMeasureNs1724.IsLogExpIffPred]
  obtain ⟨h_step_hyp_56632, h_step_hyp_10188, ⟨Ω, h_step_hyp_48474⟩, h_step_hyp_48338⟩ := hR _ (by omega) Θ B x w sc h η n m (σ ⊕ σ) (Fintype.card σ) N' eq
    (coreArithmeticDef_1222 a) (combinatoricsGraphDef_390 σ eq eq₂) U hh hη val_fld_128 ConvexMeasureNs2026
  obtain ⟨h_lt_hyp_1466, hM1, hM2, hM3, val_fld_6034, h_log_hyp_70, h5, h_step_hyp_54580, h_step_hyp_33396⟩ := matrix_eq_zero_lem_168 _ (by omega) Θ B x w sc h η n m (σ ⊕ σ)
    (Fintype.card σ) N' eq (coreArithmeticDef_1222 a) (combinatoricsGraphDef_390 σ eq eq₂) U ConvexMeasureNs2026
  have hqf : combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) = fun α => 2 ^ combinatoricsGraphDef_390 σ eq eq₂ α := funext (combinatorics_graph_lt_lem_266 eq eq₂)
  have h_step_hyp_43946 : ArtinDedekindLSeries.Frame c₀ sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)) (2 * Θ) (eq * Real.log 2) N'
      (combinatoricsGraphDef_110 h η a) (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂)) Ω := by
    rw [hqf]
    exact h_step_hyp_48474
  let J : ∀ α, w.ConvexMeasureNs1206 sc (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) α) (combinatoricsGraphDef_110 h η a α) := fun α =>
    Sum.rec (motive := fun α => w.ConvexMeasureNs1206 sc (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) α) (combinatoricsGraphDef_110 h η a α))
      (fun β => (h_lt_hyp_1466 (Sum.inl β)).some) (fun β => (h_lt_hyp_1466 (Sum.inr β)).some) α
  let M : σ ⊕ σ → ℕ := fun α => 2 ^ (combinatoricsGraphDef_390 σ eq eq₂ α + 2 * sc.n)
  have h_le_hyp_13224 : ∀ α, ((combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) α : ℕ) : ℝ) *
      ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β * sc.T) ^ c₀ ≤ M α := by
    intro α
    rw [hβ, combinatorics_graph_lt_lem_266]
    exact hM1 α
  have h_step_hyp_37602 : ∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) α →
      Nonempty (w.ConvexMeasureNs1206 sc Q (combinatoricsGraphDef_110 h η a α)) := by
    intro α Q _ h1 h2
    rw [combinatorics_graph_lt_lem_266] at h2
    exact hM3 α Q h1 h2
  let q' : σ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_le_hyp_10924 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_step_hyp_26940 : ∀ i, (q' i : ℝ) * ((ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β * sc.T) ^ (2 * c₀) ≤
      combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) := by
    intro i
    rw [hβ, combinatorics_graph_lt_lem_266]
    push_cast [q']
    exact h_step_hyp_54580 (Sum.inr i)
  let ζ' : ∀ i, ZmodLogZmodStruct w sc (q' i) (combinatoricsGraphDef_110 h η a (Sum.inr i)) := fun i => (h_step_hyp_33396 (Sum.inr i)).choose
  have hζ' : ∀ i (X : towerBound → ZMod (q' i)), MatrixLinearNs1134 X →
      |norm_integral_eq_of_measurable_lem ((ζ' i).Y X) ^ 2 - sumIntegralDef sc.n (combinatoricsGraphDef_110 h η a (Sum.inr i)) (combinatoricsGraphDef_110 h η a (Sum.inr i))| ≤
        1 / sc.T := fun i X hX => (h_step_hyp_33396 (Sum.inr i)).choose_spec.finrank_abs_zmod_eq_lem X hX
  obtain ⟨h_step_hyp_55514, h_step_hyp_50368, h_step_hyp_7920, h_step_hyp_28466, h_step_hyp_47996⟩ := s.sum_ne_zero_of_abs_lem
  have hν := log_sqrt_card_le_lem_8 ce (c₁ + c₂ + c₄) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em ν H s
  obtain ⟨⟨h_step_hyp_18218, h_step_hyp_56982, h_step_hyp_26310, h_step_hyp_13752, h_step_hyp_22328⟩, ⟨val_fld_1828, val_fld_1404, h_step_hyp_60932, h_step_hyp_7236, h_step_hyp_20640, h_step_hyp_6526, h_step_hyp_11856, h_step_hyp_16916⟩, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070, h_ne_zero_hyp_1104, h_le_hyp_3226, h_le_hyp_20,
    h_step_hyp_17970, h_ne_zero_hyp_1738, h_ne_hyp_386, h_step_hyp_41368⟩ := hN _ (by omega) Θ B x w sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H q'
    (fun _ => rfl) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T)
    (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) (e + 2 / sc.T) rfl rfl rfl rfl
  have h_lt_hyp_1316 := log_sqrt_prop_lem (N := N') h_step_hyp_48338 h_step_hyp_56982 h_step_hyp_26310 h_step_hyp_13752 s.rat hν h_step_hyp_22328 h_step_hyp_18218
  have core_arithmetic_le_lem_1142 := combinatorics_graph_prop_of_sqrt_card_lem_2 (fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988) N' h_step_hyp_47996
  have h_eq_hyp_6070 : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ combinatoricsGraphDef_390 σ eq eq₂ α : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_1222 a α).convex_measure_eq_lem_2594 h η)) := fun α =>
    ⟨M α, inferInstance, (val_fld_6034 α).1, (val_fld_6034 α).2.2.2,
      hM3 α (M α) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have hcf : ∀ k : (σ ⊕ σ) × Fin N', MatrixLinearExpansionNs (absZmodDef_12 (fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988) N' k)
      ((J k.1).toArtinGaloisNs814.toConvexMeasureNs1988) (2 / sc.T) := by
    rintro ⟨α | α, i⟩
    · exact (core_arithmetic_prop_of_log_lem_14 (q := 2 ^ eq₂) h_step_hyp_56632 (h_log_hyp_70 (Sum.inl α)) (h_eq_hyp_6070 (Sum.inl α)) (h_step_hyp_50368 α) (J (Sum.inl α))).1
    · exact (core_arithmetic_prop_of_log_lem_14 (q := 2 ^ eq) h_step_hyp_56632 (h_log_hyp_70 (Sum.inr α)) (h_eq_hyp_6070 (Sum.inr α)) (h_step_hyp_55514 α) (J (Sum.inr α))).1
  have h_mem_hyp_1250 := MatrixLinearExpansionNs.coreArithmeticDef_34 hcf
  have hy₀ : ∀ X : towerBound → ∀ k : (σ ⊕ σ) × Fin N', ZMod (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) k.1), MatrixLinearNs1134 X →
      w.ConvexMeasureNs14 ((convexMeasureDef_450 N' s.y).Y X) (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) *
        Real.log sc.T) (N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2)) (Real.sqrt N' * o + 1 / sc.T) ∧
      dist ((convexMeasureDef_450 N' s.y).Y X) (w.zmodDef_132 N' J fun k ω => X ω k) ≤
        (e + 2 / sc.T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) := fun X hX =>
    ⟨h_lt_hyp_1316 X hX, le_trans (dist_triangle _ _ _) (le_trans (add_le_add (core_arithmetic_le_lem_1142 X hX) (h_mem_hyp_1250 X hX)) val_fld_6070)⟩
  have hI : IsArtinGaloisEqPred1330 w.A := fun ℓ x x' hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'
  obtain ⟨CoreArithmeticNs3504, h_le_hyp_12796, y', -, hnr, log_height_finrank_eq_zero_of_mvpoly_poly_lem, h_finrank_le_hyp_74, hkp, h_cont_hyp_126⟩ := h_le_hyp_866 w hI sc (ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η))
    (2 * Θ) (eq * Real.log 2) h_step_hyp_10188 σ σ N' (combinatoricsGraphDef_110 h η a) (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂)) Ω h_step_hyp_43946 J M h_le_hyp_13224 hM2 h_step_hyp_37602 q'
    h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' (convexMeasureDef_450 N' s.y) _ _ _ (e + 2 / sc.T) hy₀ val_fld_1828 val_fld_1404 h_step_hyp_60932 (by rw [hβ]; exact h_step_hyp_7236) h_step_hyp_20640 h_step_hyp_6526 h_step_hyp_11856 h_step_hyp_16916
    ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_step_hyp_48338 convexMeasureDef_106 (by rw [hβ]; exact polynomial_rings_le_lem_1608) (by rw [hβ]; exact polynomial_rings_le_lem_1756)
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg (by linarith) _
  have hmn : m ≤ sc.n := by
    have := H.combinatorics_graph_le_lem_680
    rw [← H.n_eq] at this
    exact_mod_cast this
  have h_step_hyp_26324 : ∀ k : σ × Fin N', (coreArithmeticDef_1882 (a k.1) (1 / 2)).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun k =>
    CombinatoricsGraphNs678.CoreArithmeticNs1030.core_arithmetic_eq_lem_9228 (H.core_arithmetic_le_lem_1480 k.1) _
  have h_step_hyp_31638 : ∀ k : σ × Fin N', MatrixLinearExpansionNs ((J (Sum.inl k.1)).toArtinGaloisNs814.toConvexMeasureNs1988) ((h_step_hyp_50368 k.1).toConvexMeasureNs1988) (2 / sc.T) := fun k =>
    (core_arithmetic_prop_of_log_lem_14 (q := 2 ^ eq₂) h_step_hyp_56632 (h_log_hyp_70 (Sum.inl k.1)) (h_eq_hyp_6070 (Sum.inl k.1)) (h_step_hyp_50368 k.1) (J (Sum.inl k.1))).2
  have h_step_hyp_2714 : MatrixLinearExpansionNs y' (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ × Fin N' => (h_step_hyp_50368 k.1).toConvexMeasureNs1988)
      ((e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2)) := fun X hX =>
    le_trans (dist_triangle _ _ _) (add_le_add (hnr X hX) (MatrixLinearExpansionNs.coreArithmeticDef_34 h_step_hyp_31638 X hX))
  have h_eq_hyp_1056 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun k : (σ ⊕ σ) × Fin N' => combinatoricsGraphDef_110 h η a k.1) (convexMeasureDef_450 N' s.y)
      (3 * sc.n * Real.log sc.Y) U δ := by
    rw [combinatorics_graph_eq_lem_3954]
    exact combinatorics_graph_eq_of_zmod_lem_44 N' s.abv
  refine ⟨⟨y', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hβ] at log_height_finrank_eq_zero_of_mvpoly_poly_lem
    exact witt_subspace_prop_lem_1006 log_height_finrank_eq_zero_of_mvpoly_poly_lem h_le_hyp_3226 h_ne_zero_hyp_1104 h_le_hyp_20
  · by_cases hx : ∃ X : towerBound → (Box fun _ : σ × Fin N' => 2 ^ eq₂), MatrixLinearNs1134 X
    · obtain ⟨X, hX⟩ := hx
      refine (le_of_eq (matrix_linear_exists_lem_1344 y' X hX)).trans ?_
      have e1 := CoreArithmeticNs4016.core_arithmetic_le_lem_6364 (y'.Y X) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ × Fin N' => (h_step_hyp_50368 k.1).toConvexMeasureNs1988).Y X)
      have e2 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ × Fin N' => (h_step_hyp_50368 k.1).toConvexMeasureNs1988).Y X) ^ 2 ≤
          (m + 1) * Fintype.card (σ × Fin N') :=
        ConvexMeasureNs642.card_le_of_zmod_lem_30 (q := 2 ^ eq₂) (a := fun k : σ × Fin N' => coreArithmeticDef_1882 (a k.1) (1 / 2))
          val_fld_5822 hh hη val_fld_128 hmn h_step_hyp_26324 (fun k => h_step_hyp_50368 k.1) (fun k => h_step_hyp_28466 k.1) X hX
      have matrix_linear_eq_lem_662 : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ × Fin N' => (h_step_hyp_50368 k.1).toConvexMeasureNs1988).Y X) ≤
          Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := (le_abs_self _).trans (Real.abs_le_sqrt e2)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have matrix_linear_eq_lem_8308 : Real.sqrt (Fintype.card (σ × Fin N')) ≤ Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
      have core_arithmetic_eq_lem_18972 := Real.sqrt_nonneg ((m + 1) * Fintype.card (σ × Fin N'))
      have matrix_linear_eq_lem_9940 := (h_step_hyp_2714 X hX).trans h_ne_zero_hyp_1738
      calc norm_integral_eq_of_measurable_lem (y'.Y X) ≤ _ := e1
        _ ≤ Real.sqrt (Fintype.card (σ × Fin N')) + Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) :=
          add_le_add matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
        _ ≤ C * Real.sqrt ((m + 1) * Fintype.card (σ × Fin N')) := by
          have h7 := mul_le_mul_of_nonneg_right val_fld_1540 core_arithmetic_eq_lem_18972
          linarith
    · unfold coreArithmeticDef_414
      rw [dif_neg hx]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  · exact ⟨fun k => h_step_hyp_50368 k.1, fun k => h_step_hyp_28466 k.1, fun X hX => (h_step_hyp_2714 X hX).trans h_step_hyp_17970⟩
  · intro Q _ hQ hQl ConvexMeasureNs1100
    have hU' : U - eq * Real.log 2 - ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T ≤ U := by
      have u1 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
      have core_arithmetic_eq_lem_20322 : 0 ≤ ((c₁ + c₂ + c₄ : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg val_fld_5822)
      linarith only [u1, core_arithmetic_eq_lem_20322]
    have hk := core_arithmetic_prop_of_log_zmod_lem (convexMeasureDef_450 N' s.y) h_eq_hyp_1056 (Q₀ := fun _ : σ => 2 ^ (eq + 2 * sc.n))
      (fun j => (val_fld_6034 (Sum.inr j)).1)
      (fun j => ⟨(val_fld_6034 (Sum.inr j)).2.1, (val_fld_6034 (Sum.inr j)).2.2.1.trans (by
        have wittMvpolyPolyDef_84 := Real.log_nonneg val_fld_5822
        linarith only [wittMvpolyPolyDef_84])⟩)
      (fun j => (hM3 (Sum.inr j) (2 ^ (eq + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some)
      (Q := Q) hQ (fun k => ⟨(hQl k).1, (hQl k).2.trans hU'⟩) ConvexMeasureNs1100
    refine polynomial_rings_prop_lem_1776 (hkp _ _ hk) ?_
    have norm_le_lem_26 : (Fintype.card ((σ ⊕ σ) × Fin N') : ℝ) = 2 * Fintype.card (σ × Fin N') := by
      simp only [Fintype.card_prod, Fintype.card_sum]
      push_cast
      ring
    have det_eq_lem_132 : Real.sqrt 2 ≤ 2 := by
      have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h2 := Real.sqrt_nonneg 2
      nlinarith only [h1, h2]
    have hδ := H.prop_fld_1998
    have matrix_linear_exists_of_surj_lem : δ * Real.sqrt 2 ≤ C * δ + ConvexMeasureNs1482.tendstoDef sc 9 := by
      have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left det_eq_lem_132 hδ
      have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right val_fld_1540 hδ
      linarith only [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, h_sum_hyp_8]
    rw [norm_le_lem_26, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ * (Real.sqrt 2 * Real.sqrt (Fintype.card (σ × Fin N'))) =
        (δ * Real.sqrt 2) * Real.sqrt (Fintype.card (σ × Fin N')) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right matrix_linear_exists_of_surj_lem (Real.sqrt_nonneg _)
  · intro ζ₁ hζ₁
    have h1 := combinatorics_graph_prop_of_sqrt_card_lem s.upper N' ζ₁ hζ₁
    have h2 := h_cont_hyp_126 (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ₁ k).toConvexMeasureNs1988)) (core_arithmetic_le_lem_1264 σ q₃ N') _ h1
    have hact : (IsCoreArithmeticIffPred66 (core_arithmetic_le_lem_1264 σ q₃ N') : (∀ k : σ × Fin N', ZMod (combinatoricsGraphDef_344 σ (2 ^ eq) (2 ^ eq₂) (Sum.inl k.1))) →
        (Box fun _ : σ × Fin N' => q₃) → _) = IsZmodZmodEqPred20 := by
      funext X d k
      simp [IsCoreArithmeticIffPred66, IsZmodZmodEqPred20, core_arithmetic_le_lem_1264]
    rw [hact] at h2
    refine polynomial_rings_prop_lem_1776 (CoreArithmeticNs3578.core_arithmetic_eq_lem_2206 (fun X hX => ?_) h2) ?_
    · show _ = (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ _
      rw [CoreArithmeticNs3666.zero_smul', PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h_sum_hyp_8) (Real.sqrt_nonneg _)
  · exact convex_measure_prop_lem_278 (h_finrank_le_hyp_74 CoreArithmeticNs3798 (N' * h_step_hyp_51048) (N' * em) (combinatorics_graph_prop_lem_588 N' s.mod) polynomial_rings_le_lem_1080) h_ne_hyp_386 h_step_hyp_41368

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
