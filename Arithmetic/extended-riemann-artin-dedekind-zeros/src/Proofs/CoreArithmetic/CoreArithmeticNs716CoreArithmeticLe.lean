module

public import Proofs.CoreArithmetic.CoreArithmeticNs716CoreArithmeticStruct472
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem core_arithmetic_le_lem_3364 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) {E : ℝ} (hh : 0 ≤ h)
    (hη : 0 < η) (hE : 0 ≤ E) : 0 ≤ logCardSumDef_2 h η m f e E := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) := fun α =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  unfold logCardSumDef_2
  refine add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun α _ => ?_)) (mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) hE)
  exact mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))

theorem core_arithmetic_prop_of_log_card_lem_16 {h η : ℝ} {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ)
    (E : ℝ) (hf : ∀ ℓ k, f ℓ k ≤ m) (hr : r < m) :
    logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E =
      h * (∑ α : ArtinGaloisNs2458 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α)) η m 0 (logDef_38 η)) * (side * Real.log 2) +
        h * (∑ i : CoreArithmeticStruct472 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f (Sum.inr i))) η m 0 (logDef_38 η)) *
          (side * Real.log 2) +
        h * Fintype.card (Λ × Fin (m + 1)) * E := by
  have h_step_hyp_35682 : ∀ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (if m ≤ (α.2 : ℕ) + r then AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (side * Real.log 2) else 0) +
      (if 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m then
        AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (side * Real.log 2) else 0) := by
    intro α
    by_cases h0 : (α.2 : ℕ) = 0
    · have hd : ∀ k, convexMeasureDef_848 m f α k = 0 := fun k => by
        simp only [convexMeasureDef_848]
        have := hf α.1 k
        omega
      have hz : AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) = 0 := by
        unfold convexMeasureDef_310
        simp only [AbelianHeightsNs136.wt, AbelianHeightsNs136.IsCoreArithmeticLtPred22, hd]
        simp
      rw [hz]
      simp
    · rw [if_neg h0]
      by_cases hk : m ≤ (α.2 : ℕ) + r
      · rw [if_pos hk, if_neg (by omega)]
        ring
      · rw [if_neg hk, if_pos (by omega)]
        ring
  have hK : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r),
      AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (side * Real.log 2) =
      (∑ α : ArtinGaloisNs2458 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α)) η m 0 (logDef_38 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r) _
      (fun α => by simp)]
    rfl
  have hD : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m),
      AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) * (side * Real.log 2) =
      (∑ i : CoreArithmeticStruct472 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f (Sum.inr i))) η m 0 (logDef_38 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m) _
      (fun α => by simp)]
    rfl
  have hsum : ∑ α : Λ × Fin (m + 1), AbelianHeightsNs136.wt (convexMeasureDef_310 m f α) η m 0 (logDef_38 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (∑ α : ArtinGaloisNs2458 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α)) η m 0 (logDef_38 η)) * (side * Real.log 2) +
      (∑ i : CoreArithmeticStruct472 m r Λ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_552 f (Sum.inr i))) η m 0 (logDef_38 η)) * (side * Real.log 2) := by
    rw [Finset.sum_congr rfl (fun α _ => h_step_hyp_35682 α), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, hK, hD]
  unfold logCardSumDef_2
  rw [hsum]
  ring

theorem card_le_lem_640 (m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
  refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
  · subst hab
    rfl
  · subst hab
    omega
  · subst hab
    omega
  · subst hab
    rfl

theorem card_le_lem_352 {cp : ℝ} (hcp : 0 < cp) {m r : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (hm : cp * m ≤ 3 * r) (hr : r < m) :
    (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) : ℝ) ≤ 3 / cp * Fintype.card (ArtinGaloisNs2458 m r Λ) := by
  have hL : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h1 : (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) : ℝ) ≤ (m + 1) * Fintype.card Λ := by
    have h := card_le_lem_640 m r Λ
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Fintype.card (ArtinGaloisNs2458 m r Λ ⊕ CoreArithmeticStruct472 m r Λ) : ℝ) ≤ ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ((r : ℝ) + 1) * Fintype.card Λ ≤ Fintype.card (ArtinGaloisNs2458 m r Λ) := by
    have hinj : Function.Injective (fun p : Λ × Fin (r + 1) =>
        (⟨(p.1, ⟨m - r + p.2, by have := p.2.isLt; omega⟩), by
          show m ≤ m - r + (p.2 : ℕ) + r
          omega⟩ : ArtinGaloisNs2458 m r Λ)) := by
      intro p q h
      have h1 := congrArg (fun x : ArtinGaloisNs2458 m r Λ => x.1.1) h
      have h2 := congrArg (fun x : ArtinGaloisNs2458 m r Λ => (x.1.2 : ℕ)) h
      simp only at h1 h2
      exact Prod.ext h1 (Fin.ext (by omega))
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((Fintype.card Λ * (r + 1) : ℕ) : ℝ) ≤ Fintype.card (ArtinGaloisNs2458 m r Λ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrm : (r : ℝ) < m := by exact_mod_cast hr
  have h_lt_hyp_680 : cp < 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hm0.le
    linarith
  have h3 : cp * ((m + 1) * Fintype.card Λ) ≤ 3 * ((r + 1) * Fintype.card Λ) := by
    have h4 : cp * (m + 1) ≤ 3 * (r + 1) := by linarith
    have := mul_le_mul_of_nonneg_right h4 hL
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
  have h5 := mul_le_mul_of_nonneg_right h1 hcp.le
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs716
