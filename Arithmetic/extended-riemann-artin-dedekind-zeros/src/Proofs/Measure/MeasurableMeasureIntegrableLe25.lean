module

public import Proofs.Measure.MeasurableMeasurePoly
public import Proofs.Measure.MeasurableMeasureIntegrable66
public import Proofs.Measure.MeasurableMeasurePrimeEq6
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero6

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem sum_le_of_zmod_finset_lem_13 (L : NnrealStruct2 p n) {B : Set ℝ} (hB : measurableDef L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (h_step_9115 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    primeSumDef p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) ≤
      ∑ v ∈ N, (primeSumDef p n (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) +
          primeDef_70 p n (nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e)) -
        δ * primeFinsetSumDef_8 p n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) := by
  classical
  haveI : IsFiniteMeasure (measureEnnrealDef p) := aux_sym_9833.AuxNs257.aux_lem_18775
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := aux_sym_9833.Cone.MeasurableMeasureNs26.measurable_lem_7
  set kl := nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e with h_step_14203
  have h_step_31338 : ∀ i j, Measurable (kl i j) := fun i j => MeasurableMeasureNs79.measurable_lem_73 L hB.1 r e i j
  have h_step_24121 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, (kl i j μ : ℝ) ≤ C := fun i j => MeasurableMeasureNs79.aux_le_lem_1893 L r e i j
  have aux_sym_11019 := fun v => aux_eq_zero_lem_1337 L hB hrp he (e - c v)
  have h_step_50446 : ∀ v i j, Measurable (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j) := fun v i j => ((aux_sym_11019 v).1 i).1 j
  have h_step_32025 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (aux_sym_11019 v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have h_step_52407 : ∀ v i j, Measurable ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((aux_sym_11019 v).2.1 i).1 j
  have h_step_32560 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (aux_sym_11019 v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ aux_decl_165 p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ aux_decl_165 p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
    fun f g hf hg ⟨aux_sym_2554, hCf⟩ ⟨aux_sym_2711, h_step_21196⟩ => MeasurableMeasureNs79.integrable_of_measurable_nnreal_lem_10 hf hg hCf h_step_21196
  have e1 := MeasurableMeasureNs79.integral_finset_eq_of_measurable_lem (n := n) kl kl h_step_31338 h_step_31338 h_step_24121 h_step_24121
  have e2 : ∀ v, primeSumDef p n (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂measureEnnrealDef p := fun v =>
    MeasurableMeasureNs79.integral_finset_eq_of_measurable_lem _ _ (h_step_50446 v) h_step_31338 (h_step_32025 v) h_step_24121
  have aux_sym_7858 : ∀ v, primeDef_70 p n ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂measureEnnrealDef p := fun v =>
    MeasurableMeasureNs79.integral_finset_eq_of_measurable_lem _ (kl ∘ Fin.rev) (h_step_52407 v) (fun i j => h_step_31338 _ j) (h_step_32560 v) (fun i j => h_step_24121 _ j)
  have aux_sym_755 : primeFinsetSumDef_8 p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in aux_decl_165 p, ∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂measureEnnrealDef p := by
    unfold primeFinsetSumDef_8
    simp only [MeasurableMeasureNs79.integral_eq_of_nnreal_lem_9]
    calc 2 * ∑ i : Fin (r + 1), aux_sym_7793 r i * ∑ j ∈ Finset.range n,
          ∫ μ in aux_decl_165 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂measureEnnrealDef p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * aux_sym_7793 r i * ∫ μ in aux_decl_165 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂measureEnnrealDef p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * aux_sym_7793 r i * ∫ μ in aux_decl_165 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂measureEnnrealDef p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (h_step_31338 i j) hμm (h_step_24121 i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, aux_sym_755]
  simp only [e2, aux_sym_7858]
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
  have aux_sym_10424 : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (h_step_31338 i j) (h_step_31338 i j) (h_step_24121 i j) (h_step_24121 i j)
  have h_step_16250 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((measureEnnrealDef p).restrict (aux_decl_165 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_step_50446 v i j) (h_step_31338 i j) (h_step_32025 v i j) (h_step_24121 i j)
  have h_step_19837 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((measureEnnrealDef p).restrict (aux_decl_165 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_step_52407 v i j) (h_step_31338 _ j) (h_step_32560 v i j) (h_step_24121 _ j)
  have aux_sym_7984 : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (h_step_31338 i j) hμm (h_step_24121 i j) ⟨p, hμC⟩).const_mul _
  have aux_sym_8263 : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
    integrable_finset_sum _ fun v _ => (h_step_16250 v).add (h_step_19837 v)
  have h1 : ∫ μ in aux_decl_165 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂measureEnnrealDef p =
      ∑ v ∈ N, ∫ μ in aux_decl_165 p, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂measureEnnrealDef p :=
    integral_finset_sum N fun v _ => (h_step_16250 v).add (h_step_19837 v)
  have h2 : ∀ v, ∫ μ in aux_decl_165 p, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂measureEnnrealDef p =
      (∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂measureEnnrealDef p) + ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂measureEnnrealDef p := fun v => integral_add (h_step_16250 v) (h_step_19837 v)
  have h3 : ∫ μ in aux_decl_165 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂measureEnnrealDef p =
      (∫ μ in aux_decl_165 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂measureEnnrealDef p) - ∫ μ in aux_decl_165 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂measureEnnrealDef p :=
    integral_sub aux_sym_8263 (aux_sym_7984.const_mul _)
  have h4 : ∫ μ in aux_decl_165 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂measureEnnrealDef p = (δ : ℝ) * ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂measureEnnrealDef p :=
    integral_const_mul _ _
  have h_step_33604 : ∑ v ∈ N, ((∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂measureEnnrealDef p) + ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂measureEnnrealDef p) -
      (δ : ℝ) * ∫ μ in aux_decl_165 p, (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂measureEnnrealDef p =
      ∫ μ in aux_decl_165 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (aux_sym_10145 r L.a (auxDef_12375 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * aux_sym_7793 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂measureEnnrealDef p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [h_step_33604]
  refine integral_mono_ae aux_sym_10424 (aux_sym_8263.sub (aux_sym_7984.const_mul _)) (ae_restrict_of_forall_mem h_step_41930 fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := MeasurableMeasureNs79.sum_le_of_zmod_finset_lem_3 L hB he N hN c δ h_step_9115 j hμ (r := r)
  have h_step_28251 : ∀ v, ∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((nnrealDef_165 r L.a (auxDef_12375 L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [h_step_28251, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end aux_sym_10207.AuxNs4689
