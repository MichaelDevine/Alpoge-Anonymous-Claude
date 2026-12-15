import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential SchemesCurvesNs914

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem schemes_curves_mem_lem_118 {f : X.functionField} {a : L} (h : Value2 p f a) :
    f ∈ localRing (sum_eq_lem_44 p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem schemes_curves_prop_lem_212 {f g : X.functionField} {a b : L} (hf : Value2 p f a)
    (hg : Value2 p g b) :
    Value2 p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem schemes_curves_prop_lem_982 {f : X.functionField} {a : L} (hf : Value2 p f a) (m : ℕ) :
    Value2 p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem schemes_curves_eq_lem_992 (matrixLinearDef_1286 : SchemesCurvesNs258) {f : X.functionField} {a b : L}
    (ha : Value2 p f a) (hb : Value2 p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := matrixLinearDef_1286 X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem schemes_curves_prop_lem_1102 (matrixLinearDef_1286 : SchemesCurvesNs258) {f : X.functionField} {a : L} (ha : Value2 p f a)
    (ha0 : a ≠ 0) :
    Value2 p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, h_integrable_hyp_66⟩, -⟩ := matrixLinearDef_1286 X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (h_integrable_hyp_66 ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem schemes_curves_eq_lem_3374 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    power_2 k m (a • ω) = a ^ m • power_2 k m ω := by
  unfold power_2
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem schemes_curves_mem_lem_354 (matrixLinearDef_1286 : SchemesCurvesNs258) (IsMvpolyPolyIrredExistsPred : CoreArithmeticNs102) (SL : CoreArithmeticNs910)
    {Φ : SchemesCurvesNs914} {E : Type} [Field E] (φ : Φ.CoreArithmeticNs1128 E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (h_le_hyp_5262 : κ ≠ 0) (hκ : Value2 φ.q (Φ.c (φ.i y) / Φ.c (sum_eq_lem_44 φ.q)) κ)
    (hη : Value2 φ.q (η / Φ.c (sum_eq_lem_44 φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ localRing (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ localRing y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      sum_eq_lem_44 p = y → (Value2 (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ Value2 p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := IsMvpolyPolyIrredExistsPred φ.C.X Φ.X φ.i
  obtain ⟨f', h_step_hyp_56364, h_step_hyp_3016, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (sum_eq_lem_44 φ.q)).1
  have hg : Value2 φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := schemes_curves_prop_lem_212 _ hη
      (schemes_curves_prop_lem_982 _ (schemes_curves_prop_lem_1102 _ matrixLinearDef_1286 hκ h_le_hyp_5262) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := schemes_curves_eq_lem_992 _ matrixLinearDef_1286 h_step_hyp_56364 hg
  exact ⟨h_step_hyp_3016, hiff⟩

end


theorem schemes_curves_eq_lem_3304 : IsCoreArithmeticEqPred1116 := by
  intro G _ matrixLinearDef_1286 IsMvpolyPolyIrredExistsPred MatrixLinearNs2564 MatrixLinearNs1980 SL coreArithmeticDef_2528 MatrixLinearNs1342 Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.core_arithmetic_eq_lem_11654 E φ.C 0).1 x
  obtain ⟨-, h_mem_hyp_616, h_step_hyp_56518⟩ := MatrixLinearNs1980 E φ.C x τ hτ
  obtain ⟨ϑ, val_fld_2606⟩ := coreArithmeticDef_2528 Φ E φ
  obtain ⟨h_step_hyp_19924, h_step_hyp_19692, h_step_hyp_33058, hreg, linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46, e0, he0, h_step_hyp_28504⟩ := MatrixLinearNs1342 Φ E φ ϑ val_fld_2606 x.polynomial_rings_prop_lem_22
  obtain ⟨e2, h_eq_hyp_6990, h_step_hyp_32778⟩ := hreg τ h_mem_hyp_616
  obtain ⟨e1, h_eq_hyp_5412, h_step_hyp_42988⟩ := h_step_hyp_56518 linear_recurrence_eq_lem_96 core_arithmetic_eq_zero_lem_46
  have he : e0 = e1 * e2 := by
    have h := h_step_hyp_28504.symm.trans h_step_hyp_42988
    rw [h_step_hyp_32778, smul_smul] at h
    have h' := smul_left_injective φ.C.field val_fld_2606.1 h
    exact mul_right_cancel₀ h_step_hyp_19692 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have matrix_linear_eq_lem_6442 : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have h_mem_hyp_3002 : e2⁻¹ ∈ localRing x.polynomial_rings_prop_lem_22 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem h_eq_hyp_5412 he0.2.2
  obtain ⟨⟨ψ, h_mem_hyp_1128, h_step_hyp_29700⟩, -⟩ := matrixLinearDef_1286 φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, h_mem_hyp_3002⟩ = l := ⟨_, rfl⟩
  have h_le_hyp_14946 : Value2 x.1 e2⁻¹ l := (h_mem_hyp_1128 _ _).2 ⟨h_mem_hyp_3002, hl⟩
  have h_ne_zero_hyp_608 : l ≠ 0 :=
    hl ▸ (h_step_hyp_29700 ⟨e2⁻¹, h_mem_hyp_3002⟩).2 ⟨inv_ne_zero matrix_linear_eq_lem_6442, h_mem_hyp_3002, by rw [inv_inv]; exact h_eq_hyp_6990⟩
  have hw0 : e2 * h_step_hyp_19924 ≠ 0 := mul_ne_zero matrix_linear_eq_lem_6442 h_step_hyp_19692
  refine ⟨τ, (e2 * h_step_hyp_19924)⁻¹, l, hτ, h_ne_zero_hyp_608, ?_, ?_⟩
  · rw [h_step_hyp_32778, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact val_fld_2606
  intro T m η η' α hT val_fld_128 hα hα0
  have h_step_hyp_61118 : sum_eq_lem_44 (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.polynomial_rings_prop_lem_22 := rfl
  rw [h_step_hyp_61118] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ h_ne_zero_hyp_608)⟩
  · simp only [pluriforms, Submodule.mem_iInf]
    intro y hy
    obtain ⟨h_step_hyp_57402, h_step_hyp_28254, h_step_hyp_44000, -, polynomial_rings_eq_lem_7266, hfy, mvpolyPolyMvpolyDef_202, h_step_hyp_43492, h_step_hyp_45690⟩ := MatrixLinearNs1342 Φ E φ ϑ val_fld_2606 y
    have hR := (schemes_curves_mem_lem_354 matrixLinearDef_1286 IsMvpolyPolyIrredExistsPred SL φ m η η' y h_step_hyp_57402 h_step_hyp_28254 h_step_hyp_44000 val_fld_128
      (hT y hy)).1
    have h_step_hyp_28132 : ϑ = (mvpolyPolyMvpolyDef_202 * h_step_hyp_57402)⁻¹ • KaehlerDifferential.D E φ.C.field polynomial_rings_eq_lem_7266 := by
      rw [h_step_hyp_45690, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_step_hyp_43492.1 h_step_hyp_28254), one_smul]
    have hs : (η' * (e2 * h_step_hyp_19924)⁻¹ ^ m) • power_2 E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * h_step_hyp_57402⁻¹ ^ m * mvpolyPolyMvpolyDef_202⁻¹ ^ m) • power_2 E m (KaehlerDifferential.D E φ.C.field polynomial_rings_eq_lem_7266) := by
      rw [mul_smul, ← schemes_curves_eq_lem_3374, h_step_hyp_32778, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, h_step_hyp_28132, schemes_curves_eq_lem_3374, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem h_step_hyp_43492.2.2 m), fun _ => polynomial_rings_eq_lem_7266, fun _ => hfy, rfl⟩
  · have hR := schemes_curves_mem_lem_354 matrixLinearDef_1286 IsMvpolyPolyIrredExistsPred SL φ m η η' x.polynomial_rings_prop_lem_22 h_step_hyp_19924 h_step_hyp_19692 h_step_hyp_33058 val_fld_128
      (by have h := schemes_curves_mem_lem_118 _ hα; rwa [h_step_hyp_61118] at h)
    have core_arithmetic_eq_lem_15176 := (hR.2 E x.1 α rfl).1 hα
    have matrix_linear_eq_lem_4296 := schemes_curves_prop_lem_212 _ core_arithmetic_eq_lem_15176 (schemes_curves_prop_lem_982 _ h_le_hyp_14946 m)
    refine ((MatrixLinearNs2564 E φ.C).2.2 x _ _).1 ?_
    convert matrix_linear_eq_lem_4296 using 1
    ring

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
