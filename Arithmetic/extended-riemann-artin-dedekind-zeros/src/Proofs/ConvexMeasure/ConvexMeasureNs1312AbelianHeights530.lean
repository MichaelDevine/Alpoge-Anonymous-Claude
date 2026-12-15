module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

def abelianHeightsDef_530 : CombinatoricsGraphPairNs Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def injDef_22 (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem inj_eq_lem_270 (π : Pl) : Function.Injective (injDef_22 e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def convexMeasureDef_300 (g : CoreArithmeticNs2422) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := AnalyticZeroFree.core_arithmetic_prop_of_matrix_lem m (⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i)

theorem convex_measure_eq_lem_2518 [Fintype σ] {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H) (π : Pl) :
    ConvexMeasureNs1776 c sc g abelianHeightsDef_530 (fun i => st (injDef_22 e π i)) m l L q₀ (fun i => N (injDef_22 e π i))
      (fun i => Q (injDef_22 e π i)) H where
  prime := h.prime
  artin_galois_le_lem_2970 := h.artin_galois_le_lem_2970
  contNormDef := h.contNormDef
  log_exp_le_lem_162 := h.log_exp_le_lem_162
  depth := h.depth
  convex_measure_eq_lem_2594 := fun _ => h.convex_measure_eq_lem_2594 _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  CombinatoricsGraphNs350 := fun _ m μ => h.CombinatoricsGraphNs350 π m μ
  convex_measure_le_lem_1188 := fun _ => h.convex_measure_le_lem_1188 _
  prop_fld_278 := fun _ => h.prop_fld_278 _
  log_fld_2 := fun _ => h.log_fld_2 _
  val_fld_5682 := fun _ => h.val_fld_5682 π
  prop_fld_720 := fun _ => h.prop_fld_720 _
  convex_measure_eq_zero_lem_708 := h.convex_measure_eq_zero_lem_708
  log_le_fld_70 := h.log_le_fld_70
  card_le := by
    have hc := Fintype.card_le_of_injective _ (inj_eq_lem_270 e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312
