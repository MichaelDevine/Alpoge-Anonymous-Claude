module

public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticStruct472
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticStruct188
public import Proofs.CoreArithmetic.CoreArithmeticNs436LogLe94
public import Proofs.CoreArithmetic.CoreArithmeticNs436ZmodEqBij
public import Proofs.CoreArithmetic.CoreArithmeticNs1014LogExp
public import Proofs.CoreArithmetic.CoreArithmeticNs1014CoreArithmetic2116
public import Proofs.CoreArithmetic.CoreArithmeticNs1014LogCardLe
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem log_card_le_lem_188 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ MatrixLinearNs650 : ℝ, 0 < MatrixLinearNs650 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → sc.n = n → LogStruct c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → ConvexMeasureNs1968 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ MatrixLinearNs650 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AbelianHeightsNs16 w sc h η (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5),
    ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + ConvexMeasureNs1482.tendstoDef sc 5) →
    Nonempty (CoreArithmeticStruct474 w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))) η m 0 (logDef_38 η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9)) := by
  obtain ⟨c₀, h_le_hyp_866⟩ := CutOutInWeight.log_le_lem_1382 hH
  obtain ⟨h_step_hyp_24850, h_le_hyp_14146⟩ := CoreArithmeticNs436.log_exists_lem_58 c₀
  obtain ⟨h_step_hyp_33594, h_step_hyp_51740⟩ := CoreArithmeticNs436.log_le_lem_94 hH c₀
  obtain ⟨h_step_hyp_35916, prop_fld_2190⟩ := CoreArithmeticNs1014.core_arithmetic_prop_lem_2116 hH
  obtain ⟨h_step_hyp_27076, h_eq_hyp_1912⟩ := CoreArithmeticNs1014.log_card_le_lem_254 c₀
  refine ⟨h_step_hyp_24850 + h_step_hyp_33594 + h_step_hyp_35916 + h_step_hyp_27076, fun MatrixLinearNs650 hKc => ?_⟩
  obtain ⟨C, val_fld_5610, val_fld_532⟩ := h_eq_hyp_1912 MatrixLinearNs650 hKc
  refine ⟨C, val_fld_5610, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := h_le_hyp_14146 ce (by omega)
  obtain ⟨c₂, matrix_eq_zero_lem_168⟩ := h_step_hyp_51740 ce (by omega)
  obtain ⟨c₃, h_mvpoly_poly_ne_zero_hyp_6⟩ := prop_fld_2190 ce (by omega)
  obtain ⟨c₄, hN⟩ := val_fld_532 ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn h_step_hyp_55878 polynomial_rings_eq_lem_148 hm h_step_hyp_43736 hg hK hN1 hN2 hz hq hη
    hD h_eq_hyp_3928 hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 s h_step_hyp_52972
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.artin_galois_le_lem_1846; positivity) hS.prop_fld_1688
  have h_lt_hyp_1032 : 0 < η := h_step_hyp_55878.coeff_eq_lem_930
  have val_fld_128 : η ≤ 1 / 50 := h_step_hyp_55878.convex_measure_le_lem_2342.trans (by norm_num)
  have hβ : (ConvexMeasureNs1724.IsLogExpIffPred hh h_lt_hyp_1032 val_fld_128 0 (logDef_38 η)).β = h := by simp [ConvexMeasureNs1724.IsLogExpIffPred]
  have hP : ∀ α, (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun α =>
    CoreArithmeticNs1014.log_prop_of_exp_lem h_lt_hyp_1032 (hg α) (fun k hk => h_step_hyp_43736 α k hk)
  have IsSubmoduleIffPred60 : CoreArithmeticNs436.CoreArithmeticStruct188 ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) (fun _ => side) U :=
    ⟨hS, hn, h_step_hyp_55878, inferInstance, by linarith [h_step_hyp_55878.names, h_step_hyp_55878.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, polynomial_rings_eq_lem_148, val_fld_4958⟩
  obtain ⟨h_step_hyp_56632, h_step_hyp_10188, ⟨Ω, h_step_hyp_48474⟩, h_step_hyp_48338⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) (fun _ => side) U hh h_lt_hyp_1032 val_fld_128 IsSubmoduleIffPred60
  obtain ⟨h_lt_hyp_1466, hM1, hM2, hM3, val_fld_6034, h_log_hyp_70, h5, h_step_hyp_54580, h_step_hyp_33396⟩ := matrix_eq_zero_lem_168 c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) (fun _ => side) U IsSubmoduleIffPred60
  obtain ⟨⟨h_step_hyp_18218, h_step_hyp_56982, h_step_hyp_26310, h_step_hyp_13752, h_step_hyp_22328, h_step_hyp_1966⟩, ⟨val_fld_1828, val_fld_1404, h_step_hyp_60932, h_step_hyp_7236, h_step_hyp_20640, h_step_hyp_6526, h_step_hyp_11856, h_step_hyp_16916⟩, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756, polynomial_rings_le_lem_1080, val_fld_6070, h_ne_zero_hyp_1104, h_le_hyp_3226,
    h_le_hyp_20, h_step_hyp_17970, h_ne_zero_hyp_1738, h_ne_hyp_386⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn h_step_hyp_55878 polynomial_rings_eq_lem_148 hm h_step_hyp_43736 hg
    hK hN1 hN2 hz hq hη hD h_eq_hyp_3928 hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644
  obtain ⟨y, hyR, h_mem_hyp_2138, hyA⟩ := h_mvpoly_poly_ne_zero_hyp_6 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) U IsSubmoduleIffPred60 hD h_step_hyp_1966 (by positivity) le_rfl h_step_hyp_18218 h_step_hyp_56982 h_step_hyp_26310 h_step_hyp_13752 h_step_hyp_22328 polynomial_rings_le_lem_644 s h_step_hyp_52972
  let J : ∀ α : σ₁ ⊕ σ₀, w.ConvexMeasureNs1206 sc (2 ^ side) ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η) := fun α => (h_lt_hyp_1466 α).some
  let MatrixLinearNs2340 : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have h_le_hyp_13224 : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((ConvexMeasureNs1724.IsLogExpIffPred hh h_lt_hyp_1032 val_fld_128 0 (logDef_38 η)).β * sc.T) ^ c₀ ≤ MatrixLinearNs2340 α := by
    intro α
    rw [hβ]
    exact hM1 α
  have h_step_hyp_37602 : ∀ α (Q : ℕ) [NeZero Q], MatrixLinearNs2340 α ≤ Q → Q ≤ MatrixLinearNs2340 α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.ConvexMeasureNs1206 sc Q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have h_le_hyp_10924 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have h_step_hyp_26940 : ∀ i, (q' i : ℝ) * ((ConvexMeasureNs1724.IsLogExpIffPred hh h_lt_hyp_1032 val_fld_128 0 (logDef_38 η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact h_step_hyp_54580 (Sum.inr i)
  let ζ' : ∀ i, ZmodLogZmodStruct w sc (q' i) ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η) := fun i =>
    (h_step_hyp_33396 (Sum.inr i)).choose
  have hζ' : ∀ i (X : towerBound → ZMod (q' i)), MatrixLinearNs1134 X →
      |norm_integral_eq_of_measurable_lem ((ζ' i).Y X) ^ 2 - sumIntegralDef sc.n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η)
        ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr i))).convex_measure_eq_lem_2594 h η)| ≤ 1 / sc.T :=
    fun i X hX => (h_step_hyp_33396 (Sum.inr i)).choose_spec.finrank_abs_zmod_eq_lem X hX
  have hy₀ : ∀ X : towerBound → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), MatrixLinearNs1134 X →
      w.ConvexMeasureNs14 (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.zmodDef_132 N J fun k ω => X ω k) ≤
          (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, h_mem_hyp_2138 J X hX⟩
  have hI : IsArtinGaloisEqPred1330 w.A := fun ℓ x x' hx hx' => convex_measure_eq_lem_1334 w.exact ℓ hx hx'
  obtain ⟨CoreArithmeticNs3504, h_le_hyp_12796, y', -, hnr, log_height_finrank_eq_zero_of_mvpoly_poly_lem, -, hkp, -⟩ := h_le_hyp_866 w hI sc (ConvexMeasureNs1724.IsLogExpIffPred hh h_lt_hyp_1032 val_fld_128 0 (logDef_38 η))
    (2 * Θ) (side * Real.log 2) h_step_hyp_10188 σ₁ σ₀ N (fun α => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η) (fun _ => 2 ^ side) Ω
    h_step_hyp_48474 J MatrixLinearNs2340 h_le_hyp_13224 hM2 h_step_hyp_37602 q' h_le_hyp_10924 h_step_hyp_26940 ζ' hζ' y _ _ _ (2 * ε + ConvexMeasureNs1482.tendstoDef sc 5 + ConvexMeasureNs1482.tendstoDef sc 6) hy₀ val_fld_1828 val_fld_1404 h_step_hyp_60932
    (by rw [hβ]; exact h_step_hyp_7236) h_step_hyp_20640 h_step_hyp_6526 h_step_hyp_11856 h_step_hyp_16916 ((h * sc.T) ^ 2) sc.T (1 / sc.T) h_step_hyp_48338 convexMeasureDef_106 (by rw [hβ]; exact polynomial_rings_le_lem_1608)
    (by rw [hβ]; exact polynomial_rings_le_lem_1756)
  have h_step_hyp_37598 : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_37598 h_ne_hyp_386
    linarith
  have h_step_hyp_8794 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : σ₁ × Fin N => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inl α.1))).convex_measure_eq_lem_2594 h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + ConvexMeasureNs1482.tendstoDef sc 9) := by
    intro Q _ hQ hQl J'
    have h_step_hyp_43780 : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (val_fld_6034 (Sum.inr j)).1
    have h_log_le_hyp_734 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(val_fld_6034 (Sum.inr j)).2.1, h_step_hyp_17970⟩
    let J₀ : ∀ j : σ₀, w.ConvexMeasureNs1206 sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inr j))).convex_measure_eq_lem_2594 h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have h_log_le_hyp_356 : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := CoreArithmeticNs436.core_arithmetic_prop_of_log_zmod_lem (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)).convex_measure_eq_lem_2594 h η) y hyA h_step_hyp_43780 h_log_le_hyp_734 J₀ hQ h_log_le_hyp_356 J'
    exact polynomial_rings_prop_lem_1776 (hkp _ _ hk) h_le_hyp_20
  let h_step_hyp_54638 : ∀ k : σ₁ × Fin N, ZmodLogZmodStruct w sc (2 ^ side) ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g (Sum.inl k.1))).convex_measure_eq_lem_2594 h η) := fun k =>
    (ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 (h_log_hyp_70 (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have h_mem_hyp_1702 : ∀ k, (h_step_hyp_54638 k).toConvexMeasureNs1988 = (J (Sum.inl k.1)).toArtinGaloisNs814.toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_54638 k) := fun k =>
    (ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 (h_log_hyp_70 (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => (h_step_hyp_54638 k).toConvexMeasureNs1988) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1
    funext k
    exact (h_mem_hyp_1702 k).1
  refine ⟨⟨⟨h_step_hyp_54638, fun k => (h_mem_hyp_1702 k).2, y', witt_subspace_prop_lem_1006 log_height_finrank_eq_zero_of_mvpoly_poly_lem val_fld_6070 (by rw [hβ]; exact polynomial_rings_le_lem_1080) h_ne_zero_hyp_1104, ?_⟩, h_step_hyp_8794⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans h_le_hyp_3226

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716
