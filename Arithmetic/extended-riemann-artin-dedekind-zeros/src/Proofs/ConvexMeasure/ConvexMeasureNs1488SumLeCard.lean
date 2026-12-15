module

public import Proofs.ConvexMeasure.ConvexMeasureNs1488ConvexMeasure38
public import Proofs.ConvexMeasure.ConvexMeasureNs472MeasurableAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1488SumEqZero

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem sum_le_of_card_lem_28 (L : ConvexMeasureStruct52 p n) {B : Set ℝ} (hB : IsMeasurableZmodLtPred L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (h_le_hyp_2496 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    primeSumPrimeDef p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) ≤
      ∑ v ∈ N, (primeSumPrimeDef p n (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) +
          primePrimeDef_12 p n (IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e)) -
        δ * sumPrimeDef_10 p n (IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e) := by
  classical
  haveI : IsFiniteMeasure (zmodDef_38 p) := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := AnalyticZeroFree.Cone.ConvexMeasureNs472.measurable_abs_le_lem
  set kl := IsConvexMeasureLtPred14 r L.a L.c L.PolynomialRingsNs1632 B e with h_step_hyp_16096
  have h_measurable_hyp_70 : ∀ i j, Measurable (kl i j) := fun i j => ConvexMeasureNs1306.measurable_prop_lem_22 L hB.1 r e i j
  have h_exists_hyp_208 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (kl i j μ : ℝ) ≤ C := fun i j => ConvexMeasureNs1306.convex_measure_le_lem_770 L r e i j
  have core_arithmetic_le_lem_6836 := fun v => convex_measure_eq_zero_lem_722 L hB hrp he (e - c v)
  have h_step_hyp_56996 : ∀ v i j, Measurable (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j) := fun v i j => ((core_arithmetic_le_lem_6836 v).1 i).1 j
  have h_step_hyp_36306 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (core_arithmetic_le_lem_6836 v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have h_measurable_hyp_116 : ∀ v i j, Measurable ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((core_arithmetic_le_lem_6836 v).2.1 i).1 j
  have h_exists_hyp_280 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (core_arithmetic_le_lem_6836 v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ matrix_linear_eq_lem_80 p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ matrix_linear_eq_lem_80 p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
    fun f g hf hg ⟨MatrixLinearNs730, hCf⟩ ⟨MatrixLinearNs774, h_mem_hyp_1704⟩ => ConvexMeasureNs1306.integrable_eq_of_measurable_lem_28 hf hg hCf h_mem_hyp_1704
  have e1 := ConvexMeasureNs1306.convex_measure_prop_of_measurable_sum_lem_4 (n := n) kl kl h_measurable_hyp_70 h_measurable_hyp_70 h_exists_hyp_208 h_exists_hyp_208
  have e2 : ∀ v, primeSumPrimeDef p n (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂zmodDef_38 p := fun v =>
    ConvexMeasureNs1306.convex_measure_prop_of_measurable_sum_lem_4 _ _ (h_step_hyp_56996 v) h_measurable_hyp_70 (h_step_hyp_36306 v) h_exists_hyp_208
  have matrix_linear_eq_lem_9940 : ∀ v, primePrimeDef_12 p n ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂zmodDef_38 p := fun v =>
    ConvexMeasureNs1306.convex_measure_prop_of_measurable_sum_lem_4 _ (kl ∘ Fin.rev) (h_measurable_hyp_116 v) (fun i j => h_measurable_hyp_70 _ j) (h_exists_hyp_280 v) (fun i j => h_exists_hyp_208 _ j)
  have matrix_linear_eq_lem_662 : sumPrimeDef_10 p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂zmodDef_38 p := by
    unfold sumPrimeDef_10
    simp only [ConvexMeasureNs1306.integral_eq_lem_380]
    calc 2 * ∑ i : Fin (r + 1), rho r i * ∑ j ∈ Finset.range n,
          ∫ μ in matrix_linear_eq_lem_80 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂zmodDef_38 p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * rho r i * ∫ μ in matrix_linear_eq_lem_80 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂zmodDef_38 p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * rho r i * ∫ μ in matrix_linear_eq_lem_80 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂zmodDef_38 p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (h_measurable_hyp_70 i j) hμm (h_exists_hyp_208 i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, matrix_linear_eq_lem_662]
  simp only [e2, matrix_linear_eq_lem_9940]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have coreArithmeticDef_2786 : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (h_measurable_hyp_70 i j) (h_measurable_hyp_70 i j) (h_exists_hyp_208 i j) (h_exists_hyp_208 i j)
  have h_step_hyp_18388 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_step_hyp_56996 v i j) (h_measurable_hyp_70 i j) (h_step_hyp_36306 v i j) (h_exists_hyp_208 i j)
  have h_integrable_hyp_52 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_measurable_hyp_116 v i j) (h_measurable_hyp_70 _ j) (h_exists_hyp_280 v i j) (h_exists_hyp_208 _ j)
  have IsAbelianHeightsExistsPred230 : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (h_measurable_hyp_70 i j) hμm (h_exists_hyp_208 i j) ⟨p, hμC⟩).const_mul _
  have ArtinGaloisNs2376 : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
    integrable_finset_sum _ fun v _ => (h_step_hyp_18388 v).add (h_integrable_hyp_52 v)
  have h1 : ∫ μ in matrix_linear_eq_lem_80 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂zmodDef_38 p =
      ∑ v ∈ N, ∫ μ in matrix_linear_eq_lem_80 p, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂zmodDef_38 p :=
    integral_finset_sum N fun v _ => (h_step_hyp_18388 v).add (h_integrable_hyp_52 v)
  have h2 : ∀ v, ∫ μ in matrix_linear_eq_lem_80 p, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂zmodDef_38 p =
      (∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂zmodDef_38 p) + ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂zmodDef_38 p := fun v => integral_add (h_step_hyp_18388 v) (h_integrable_hyp_52 v)
  have h3 : ∫ μ in matrix_linear_eq_lem_80 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂zmodDef_38 p =
      (∫ μ in matrix_linear_eq_lem_80 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂zmodDef_38 p) - ∫ μ in matrix_linear_eq_lem_80 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂zmodDef_38 p :=
    integral_sub ArtinGaloisNs2376 (IsAbelianHeightsExistsPred230.const_mul _)
  have h4 : ∫ μ in matrix_linear_eq_lem_80 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂zmodDef_38 p = (δ : ℝ) * ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂zmodDef_38 p :=
    integral_const_mul _ _
  have h_step_hyp_38058 : ∑ v ∈ N, ((∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂zmodDef_38 p) + ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂zmodDef_38 p) -
      (δ : ℝ) * ∫ μ in matrix_linear_eq_lem_80 p, (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂zmodDef_38 p =
      ∫ μ in matrix_linear_eq_lem_80 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sqrtDef_16 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * rho r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂zmodDef_38 p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [h_step_hyp_38058]
  refine integral_mono_ae coreArithmeticDef_2786 (ArtinGaloisNs2376.sub (IsAbelianHeightsExistsPred230.const_mul _)) (ae_restrict_of_forall_mem h_step_hyp_47430 fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := ConvexMeasureNs1306.sum_le_of_card_lem_4 L hB he N hN c δ h_le_hyp_2496 j hμ (r := r)
  have h_step_hyp_32032 : ∀ v, ∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((IsPrimeLePred88 r L.a (IsPrimePrimeLtPred6 L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [h_step_hyp_32032, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end ArtinDedekindLSeries.ConvexMeasureNs1488
