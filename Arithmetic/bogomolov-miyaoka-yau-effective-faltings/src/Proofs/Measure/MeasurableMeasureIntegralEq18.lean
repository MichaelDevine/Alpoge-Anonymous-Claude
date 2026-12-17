import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5545

open MeasureTheory
open scoped ComplexConjugate

theorem norm_eq_lem_9 {Y : Type} [MeasurableSpace Y] {μ : Measure Y} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ : ℝ) : ℂ) ^ 2 = inner ℂ f f := (inner_self_eq_norm_sq_to_K f).symm
  rw [MeasureTheory.L2.inner_def] at h1
  simp_rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 := integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x => ‖f x‖ ^ 2)
  push_cast at h2
  rw [h2] at h1
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h1)

theorem aux_decl_21 : auxDef_14225 := by
  intro Y V _ _ _ μ D Λ M hM hD aux_sym_1264 aux_sym_2955 hb
  let T : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun a => (hD a).toLp (D a)
      map_add' := fun a a' => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]; exact aux_sym_1264 a a'
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact aux_sym_2955 c a }
  have hT : ∀ a, (T a : Y → ℂ) =ᵐ[μ] D a := fun a => (hD a).coeFn_toLp
  have hnorm : ∀ a, ‖T a‖ ^ 2 = ∫ x, ‖D a x‖ ^ 2 ∂μ := by
    intro a
    rw [AuxNs5545.norm_eq_lem_9]
    exact integral_congr_ae ((hT a).mono fun x hx => by simp only [hx])
  have aux_sym_7917 : ∀ a, ‖Λ a‖ ≤ Real.sqrt M * ‖T a‖ := by
    intro a
    rw [← Real.sqrt_sq (norm_nonneg (Λ a)), ← Real.sqrt_sq (norm_nonneg (T a)),
      ← Real.sqrt_mul hM]
    exact Real.sqrt_le_sqrt (by rw [hnorm]; exact hb a)
  have aux_sym_5181 : LinearMap.ker T ≤ LinearMap.ker Λ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have h := aux_sym_7917 a
    rw [ha, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  let φ₀ : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ Λ aux_sym_5181).comp T.quotKerEquivRange.symm.toLinearMap
  have hφ₀ : ∀ a, φ₀ ⟨T a, LinearMap.mem_range_self T a⟩ = Λ a := by
    intro a
    simp [φ₀]
  have h_step_17733 : ∀ y, ‖φ₀ y‖ ≤ Real.sqrt M * ‖y‖ := by
    rintro ⟨y, a, rfl⟩
    rw [hφ₀]
    exact aux_sym_7917 a
  let φ : StrongDual ℂ (LinearMap.range T) := φ₀.mkContinuous (Real.sqrt M) h_step_17733
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq (LinearMap.range T) φ
  let u : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm g
  have hu : ‖u‖ ≤ Real.sqrt M := by
    simp only [u, LinearIsometryEquiv.norm_map, hgn]
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hmem : MemLp (fun x => conj (u x)) 2 μ :=
    (Lp.memLp u).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (Filter.Eventually.of_forall fun x => by simp)
  refine ⟨fun x => conj (u x), hmem, ?_, ?_⟩
  · have h1 : ∫ x, ‖conj (u x)‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
      rw [AuxNs5545.norm_eq_lem_9]
      simp
    rw [h1, ← Real.sq_sqrt hM]
    exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  · intro a
    have h1 : g (T a) = Λ a := by
      have h2 := hg ⟨T a, LinearMap.mem_range_self T a⟩
      simp only at h2
      rw [h2, ← hφ₀ a]
      rfl
    have h3 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := T a) (y := g)
    rw [← h1, ← h3, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ((hT a).mono fun x hx => ?_)
    simp only [u] at hx ⊢
    rw [← hx]
    simp [mul_comm]

end AuxNs5545

theorem AuxNs5545 : auxDef_14225 :=
  AuxNs5545.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
