module
public import Proofs.CoreArithmetic.CoreArithmeticNs3612CoreArithmetic2964
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic1720
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ConvexMeasureNs80ConvexMeasureEq
public import Proofs.CombinatoricsGraph.ArtinGaloisNs1612CombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs80 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def convexMeasureDef_186 (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (ArtinGaloisNs1314 Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ a.1.1).1), a.1.2.2), (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ a.1.1).2)
  invFun x := (((CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem convex_measure_eq_lem_3456 (hN : CombinatoricsGraphNs h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (convexMeasureDef_186 β r h₀ N₂ Φ a) =
      TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show IsCoreArithmeticLePred38 h₀ (convexMeasureDef_854 (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ t).1), (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ t).2) = _
  rw [core_arithmetic_prop_lem_2940 hN φ (Fin.rev s) (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ t).1 (CoreArithmeticNs96.coreArithmeticDef_1258 β r h₀ t).2]
  unfold TensorLiouvilleNs168.convexMeasureDef_310 TensorLiouvilleNs168.convexMeasureDef_848 CoreArithmeticNs96.coreArithmeticDef_484
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem exp_le_lem_48 {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 20) :
    Real.exp ((TensorLiouvilleNs168.logDef_38 η : ℝ) * η) ≤ 2 := by
  have h1 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold TensorLiouvilleNs168.logDef_38
    exact Int.ceil_lt_add_one _
  have h2 : (TensorLiouvilleNs168.logDef_38 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((TensorLiouvilleNs168.logDef_38 η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((TensorLiouvilleNs168.logDef_38 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have h_step_hyp_41014 : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_step_hyp_41014] at h5
  linarith

theorem exp_le_lem_410 {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem convex_measure_le_lem_504 (P : AbelianHeightsNs136) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ AbelianHeightsNs136.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (exp_le_lem_410 hη k)

theorem convex_measure_le_lem_3494 {P : AbelianHeightsNs136} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (h_le_hyp_6070 : η ≤ 1 / 20) (m : ℕ) :
    AbelianHeightsNs136.wt P η m 0 (TensorLiouvilleNs168.logDef_38 η) ≤ m := by
  have hK : (0 : ℤ) ≤ TensorLiouvilleNs168.logDef_38 η := by
    unfold TensorLiouvilleNs168.logDef_38
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : AbelianHeightsNs136.wt P η m 0 (TensorLiouvilleNs168.logDef_38 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (TensorLiouvilleNs168.logDef_38 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold AbelianHeightsNs136.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (exp_le_lem_410 hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ArtinGaloisNs38.ArtinGaloisNs1000.ArtinGaloisNs1612.exp_sum_mem_lem_6 η _ hK] at h1
  have h2 := exp_le_lem_48 hη h_le_hyp_6070
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((TensorLiouvilleNs168.logDef_38 η : ℝ) * η))]

theorem convex_measure_prop_lem_616 (hN : CombinatoricsGraphNs h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : AbelianHeightsNs16 w sc h η (IsCoreArithmeticLePred38 h₀ fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (AbelianHeightsNs16 w sc h η (TensorLiouvilleNs168.convexMeasureDef_310 r fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := core_arithmetic_eq_lem_4626 (convexMeasureDef_186 β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832 (funext fun a => convex_measure_eq_lem_3456 hN a) s'
  exact ⟨s''⟩

theorem convex_measure_le_lem_344 (hN : CombinatoricsGraphNs h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α).ConvexMeasureSitesNs2 r 0
        (TensorLiouvilleNs168.logDef_38 η) ∧
      0 ≤ AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0
        (TensorLiouvilleNs168.logDef_38 η) ∧
      AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0
        (TensorLiouvilleNs168.logDef_38 η) ≤ r := by
  have hη := hN.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 20 := by
    have := hN.prop_fld_1322
    have := hN.prop_fld_1198
    linarith
  have h_step_hyp_7150 : (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α).ConvexMeasureSitesNs2 r 0
      (TensorLiouvilleNs168.logDef_38 η) := by
    have h := convex_measure_prop_lem_1450 h₀ (P := fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1)
      (fun p => core_arithmetic_prop_lem_1776 hN p.1) (convexMeasureDef_186 β r h₀ N₂ Φ α)
    rwa [convex_measure_eq_lem_3456 hN α] at h
  exact ⟨h_step_hyp_7150, convex_measure_le_lem_504 _ hη r _, convex_measure_le_lem_3494 h_step_hyp_7150.2.1 hη h_le_hyp_6070 r⟩

theorem convex_measure_prop_of_sum_lem (hN : CombinatoricsGraphNs h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η) ≤
      ∑ α : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) α) η r 0
            (TensorLiouvilleNs168.logDef_38 η) +
        r * Fintype.card (ArtinGaloisNs1314 Φ β r × Fin N₂) := by
  have hη := hN.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 / 20 := by
    have := hN.prop_fld_1322
    have := hN.prop_fld_1198
    linarith
  have hK : (0 : ℤ) ≤ TensorLiouvilleNs168.logDef_38 η := by
    unfold TensorLiouvilleNs168.logDef_38
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := exp_le_lem_48 hη h_le_hyp_6070
  have h_step_hyp_22166 : ∀ p : ArtinGaloisNs1314 Φ β r × Fin N₂, (convexMeasureDef_854 (β := β) h η p.1).ConvexMeasureSitesNs2 r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    fun p => core_arithmetic_prop_lem_1776 hN p.1
  have hP1 : ∀ p : ArtinGaloisNs1314 Φ β r × Fin N₂, ∀ j k, convexMeasureDef_854 (β := β) h η p.1 j k ≤ 1 := fun p => (h_step_hyp_22166 p).2.1
  have core_arithmetic_exists_lem_630 : ∀ p : ArtinGaloisNs1314 Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * AbelianHeightsNs136.wt (convexMeasureDef_854 (β := β) h η p.1) η r 0 (TensorLiouvilleNs168.logDef_38 η) ≤
      ∑ l : Fin (2 ^ h₀), AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (p, l)) η r 0
        (TensorLiouvilleNs168.logDef_38 η) + r := by
    intro p
    have h1 := convex_measure_eq_of_sum_lem_6 h₀ (m := r) (k₀ := 0) (k₁ := TensorLiouvilleNs168.logDef_38 η)
      (P := fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) hP1 η p
    have h2 := exp_le_of_sum_lem_4 h₀ (P := fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1)
      h_step_hyp_22166 hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((TensorLiouvilleNs168.logDef_38 η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => core_arithmetic_exists_lem_630 p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (ArtinGaloisNs1314 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) x) η r 0 (TensorLiouvilleNs168.logDef_38 η) =
      ∑ p : ArtinGaloisNs1314 Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (p, l)) η r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (convexMeasureDef_186 β r h₀ N₂ Φ a)) η r 0
          (TensorLiouvilleNs168.logDef_38 η) =
      ∑ x : (ArtinGaloisNs1314 Φ β r × Fin N₂) × Fin (2 ^ h₀),
        AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) x) η r 0 (TensorLiouvilleNs168.logDef_38 η) :=
    Equiv.sum_comp (convexMeasureDef_186 β r h₀ N₂ Φ)
      (fun x => AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) x) η r 0 (TensorLiouvilleNs168.logDef_38 η))
  have matrix_linear_eq_lem_9940 : ∑ a : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        AbelianHeightsNs136.wt (IsCoreArithmeticLePred38 h₀ (fun p : ArtinGaloisNs1314 Φ β r × Fin N₂ => convexMeasureDef_854 (β := β) h η p.1) (convexMeasureDef_186 β r h₀ N₂ Φ a)) η r 0
          (TensorLiouvilleNs168.logDef_38 η) =
      ∑ a : (Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        AbelianHeightsNs136.wt (TensorLiouvilleNs168.convexMeasureDef_310 r (fun t : Fin (CoreArithmeticNs96.coreArithmeticDef_2400 β r h₀) × (Φ × Fin N₂) => CoreArithmeticNs96.coreArithmeticDef_484 η β r h₀ t.1) a) η r 0
          (TensorLiouvilleNs168.logDef_38 η) :=
    Finset.sum_congr rfl fun a _ => by rw [convex_measure_eq_lem_3456 hN a]
  linarith

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs2954
