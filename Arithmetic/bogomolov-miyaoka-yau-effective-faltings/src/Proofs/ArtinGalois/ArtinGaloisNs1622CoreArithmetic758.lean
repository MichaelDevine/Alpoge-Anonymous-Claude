import Proofs.ArtinGalois.ArtinGaloisNs1622ArtinGalois314

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1622

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {S : MatrixLinearNs2202 L}
  (X : Frame Ω F) (M : ComplexAnalyticNs64 Ω F S)

def coreArithmeticDef_758 (hC : LinearRecurrenceNs64) (y : Place Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.tensor_liouville_le_lem_2 y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.val_fld_5768 Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.val_fld_5768 Ω F X y _ 0 c).2]
    rfl

theorem submodule_le_lem_134 (hC : LinearRecurrenceNs64) (y : Place Ω F) (g q : F) : coreArithmeticDef_758 X hC y g q = X.tensor_liouville_le_lem_2 y (g * q) := rfl

omit [Algebra L Ω] [MatrixLinearNs232 Ω F] in
theorem artin_galois_le_of_submodule_lem_10 {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : MatrixLinearNs1310 b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  have e : ∑ k, a k • η k = ∑ k, (a k * w k) • (w k)⁻¹ • η k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw k), mul_one]
  have h := hon fun k => a k * w k
  simp only at h
  rw [e, h, ← e, map_sum]
  refine b.map_sum_le fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  calc b (a k) * b (φ (η k)) ≤ b (a k) * b (w k) := mul_le_mul_of_nonneg_left (hφ k) zero_le
    _ = b (a k * w k) := (map_mul _ _ _).symm
    _ ≤ _ := Finset.le_sup (f := fun i => b (a i * w i)) (Finset.mem_univ k)

theorem core_arithmetic_le_lem_3424 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} (hF : ConvexMeasureNs1966 X b M) (hb2 : b 2 = 1) {β : S.CoreArithmeticNs3758}
    (hβ : β ∈ S.convexMeasureDef_14) {c : Ω} (hc : c ≠ 0) {y y' : Place Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (Place Ω F)), ∀ a, y''.suppSumProdDef 0 a →
      2 * c * X.tensor_liouville_le_lem_2 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))) = y''.val a)
    (zmodDef_48 : ∀ a ∈ M.CoreArithmeticNs16 β, (∃ a' ∈ M.CoreArithmeticNs16 β, ∃ a'' ∈ M.CoreArithmeticNs16 β, a = M.par β * a' + M.par (S.matrix_linear_eq_lem_3368 β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {core_arithmetic_eq_lem_20546 δ : Ω} (hwk : core_arithmetic_eq_lem_20546 ≠ 0) (hδ : δ = 0 ∨ core_arithmetic_eq_lem_20546 = c ∧ δ = 1)
    (hη : ∃ a ∈ M.CoreArithmeticNs16 β, ∃ a' ∈ M.CoreArithmeticNs16 β, core_arithmetic_eq_lem_20546⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a') :
    b (δ - (X.tensor_liouville_le_lem_2 y (artinGaloisDef_314 X M β * η) + X.tensor_liouville_le_lem_2 y' (artinGaloisDef_314 X M β * η))) ≤ b core_arithmetic_eq_lem_20546 := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have h_mem_hyp_2528 : M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a' ∈ M.CoreArithmeticNs16 β := by
    have hp' : M.par (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := by
      rw [← M.artin_galois_iff_lem_772 β]
      exact hF.prop_fld_616 _
    rw [← M.schemes_curves_iff_lem_180 hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.schemes_curves_iff_lem_180 hC β).2 (hF.prop_fld_616 β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.MvpolyPolyCardStruct48 β
  have h_step_hyp_21680 : artinGaloisDef_314 X M β * η = algebraMap Ω F core_arithmetic_eq_lem_20546 *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))) +
        (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold artinGaloisDef_314
    have hw : algebraMap Ω F core_arithmetic_eq_lem_20546 ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have h_eq_hyp_5626 : ∀ y'' ∈ ({y, y'} : Set (Place Ω F)), M.Over y'' β →
      2 * c * X.tensor_liouville_le_lem_2 y'' (artinGaloisDef_314 X M β * η) = core_arithmetic_eq_lem_20546 * (δ + y''.val (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a')) := by
    intro y'' h_step_hyp_26576 h_mem_hyp_1504
    have h1 := hres y'' h_step_hyp_26576 1 (by simpa using y''.artin_galois_eq_lem_1500 hC.val_fld_270 1)
    have h3 := hres y'' h_step_hyp_26576 _ (h_mem_hyp_2528.1 y'' h_mem_hyp_1504)
    rw [y''.tensor_liouville_eq_zero_lem_2 hC] at h1
    rw [h_step_hyp_21680, (hC.val_fld_5768 Ω F X y'' _ 0 core_arithmetic_eq_lem_20546).2, (hC.val_fld_5768 Ω F X y'' _ _ 0).1,
      (hC.val_fld_5768 Ω F X y'' _ 0 δ).2]
    linear_combination core_arithmetic_eq_lem_20546 * δ * h1 + core_arithmetic_eq_lem_20546 * h3
  have hR := h_eq_hyp_5626 y (by simp) hy
  have hR' := h_eq_hyp_5626 y' (by simp) hy'
  have hμ := zmodDef_48 _ h_mem_hyp_2528 ⟨a, ha, a', ha', rfl⟩
  have e1 : X.tensor_liouville_le_lem_2 y (artinGaloisDef_314 X M β * η) = core_arithmetic_eq_lem_20546 * (δ + y.val (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.tensor_liouville_le_lem_2 y' (artinGaloisDef_314 X M β * η) =
      core_arithmetic_eq_lem_20546 * (δ + y'.val (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.tensor_liouville_le_lem_2 y (artinGaloisDef_314 X M β * η) + X.tensor_liouville_le_lem_2 y' (artinGaloisDef_314 X M β * η)) =
      -(core_arithmetic_eq_lem_20546 * (y.val (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a') + y'.val (M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a'))) /
        (2 * c) := by
    rw [e1, e2]
    rcases hδ with rfl | ⟨rfl, rfl⟩
    · field_simp
      ring
    · field_simp
      ring
  have hbc : 0 < b c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc)
  rw [key, map_div₀, Valuation.map_neg, map_mul, map_mul, hb2, one_mul, div_le_iff₀ hbc]
  exact mul_le_mul_of_nonneg_left hμ zero_le

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1622
