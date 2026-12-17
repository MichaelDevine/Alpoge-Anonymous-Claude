import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs6661

open MeasureTheory Set Filter Topology
open AuxNs5459 (AuxStruct22)
open scoped ContDiff

theorem aux_sym_2433 (aux_sym_3549 : AuxStruct154) (aux_sym_4070 : measureIntegrableIntegralDef) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : AuxNs2555 Y n) (φ : Y → ℝ) (t : AuxStruct22 n → ℝ) (α : Y → AuxStruct22 n)
    (b : Y → ℂ) (O : Set (AuxStruct22 n)) (hC : C.aux_sym_8606) (hφ : C.auxDef_101 φ) (hO : IsOpen O)
    (h_step_54569 : Convex ℝ O) (h_step_39395 : O ⊆ C.base) (ht : auxDef_9720 O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (aux_sym_446 : C.aux_sym_223 α)
    (aux_sym_2075 : C.complexDef_408 (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => aux_sym_3781 t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, aux_sym_3781 t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := aux_sym_3549.germ n Y C hC
  have hM := aux_sym_3549.mass n Y C hC
  set G : Y → ℝ := fun x => aux_sym_3781 t (φ ∘ C.sec x) (C.p x) (α x) (b x) with h_step_15761
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO h_step_54569 h_step_39395
  have h_step_16355 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.auxDef_2664 O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => aux_sym_3781 t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [h_step_15761]
      rw [hS.2.2.2 ξ hξ]
      exact ((aux_sym_3549.second.complex_fld_4 n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.aux_sym_8886 O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have h_step_28861 : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have h_step_2338 : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.aux_sym_8886 (AuxStruct22 n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have h_step_23559 : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.aux_sym_8886 ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := aux_sym_4070 n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO h_step_28861 ht h_step_2338 h_step_23559
      (aux_sym_446 O (σ j) hS) (aux_sym_2075 O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.aux_sym_8886 ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.aux_sym_8886 ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have aux_sym_6647 : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (aux_sym_3549.second.complex_fld_4 n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have h_step_18411 := hM.split O d σ hO hsplit
  have h_step_8567 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, h_step_18411, integrable_finsetSum_measure]
    exact fun j _ => (h_step_16355 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (aux_sym_6647 x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 h_step_8567, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero aux_sym_6647, h_step_18411,
    integral_finsetSum_measure fun j _ => (h_step_16355 j).1]
  exact Finset.sum_nonpos fun j _ => (h_step_16355 j).2

end AuxNs6661

theorem AuxNs6661 : auxDef_7039 := by
  intro aux_sym_3549 part aux_sym_4070 n Y _ _ C φ τ α b hC hφ hτ hα hb aux_sym_446 aux_sym_2075
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs6661.aux_sym_2433 aux_sym_3549 aux_sym_4070 C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb aux_sym_446 aux_sym_2075
  have hsum : (fun x => aux_sym_3781 (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, aux_sym_3781 (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact aux_sym_3549.second.aux_sym_8525 n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end aux_sym_5167.aux_sym_7962.AuxNs289
