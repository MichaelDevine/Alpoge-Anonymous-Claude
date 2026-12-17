import Proofs.IntermediateField.IntermediateFieldValuationDerivation36

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3628

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {S : AuxNs5357 L}
  (X : Frame Ω F) (M : AuxStruct121 Ω F S)

def linearMapDef_33 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.aux_sym_81 y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.fld_2548 Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.fld_2548 Ω F X y _ 0 c).2]
    rfl

theorem aux_eq_lem_8075 (hC : AuxNs2638) (y : aux_sym_9762 Ω F) (g q : F) : linearMapDef_33 X hC y g q = X.aux_sym_81 y (g * q) := rfl

omit [Algebra L Ω] [AuxNs699 Ω F] in
theorem le_of_valuation_submodule_lem_3 {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : AuxNs3290 b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.aux_eq_zero_lem_15] at h1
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

theorem aux_le_lem_5236 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} (hF : AuxStruct299 X b M) (hb2 : b 2 = 1) {β : S.aux_sym_10325}
    (hβ : β ∈ S.aux_decl_114) {c : Ω} (hc : c ≠ 0) {y y' : aux_sym_9762 Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (aux_sym_9762 Ω F)), ∀ a, y''.aux_decl_218 0 a →
      2 * c * X.aux_sym_81 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.aux_sym_2786 β)))) = y''.val a)
    (aux_sym_1515 : ∀ a ∈ M.AuxStruct4 β, (∃ a' ∈ M.AuxStruct4 β, ∃ a'' ∈ M.AuxStruct4 β, a = M.par β * a' + M.par (S.aux_sym_2786 β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {aux_sym_8840 δ : Ω} (hwk : aux_sym_8840 ≠ 0) (hδ : δ = 0 ∨ aux_sym_8840 = c ∧ δ = 1)
    (hη : ∃ a ∈ M.AuxStruct4 β, ∃ a' ∈ M.AuxStruct4 β, aux_sym_8840⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.aux_sym_2786 β) * a') :
    b (δ - (X.aux_sym_81 y (auxDef_2408 X M β * η) + X.aux_sym_81 y' (auxDef_2408 X M β * η))) ≤ b aux_sym_8840 := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have h_step_32639 : M.par β * a + M.par (S.aux_sym_2786 β) * a' ∈ M.AuxStruct4 β := by
    have hp' : M.par (S.aux_sym_2786 β) ∈ M.AuxStruct4 β := by
      rw [← M.aux_lem_29337 β]
      exact hF.fld_831 _
    rw [← M.aux_lem_23645 hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.aux_lem_23645 hC β).2 (hF.fld_831 β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.aux_sym_7960 β
  have h_step_19185 : auxDef_2408 X M β * η = algebraMap Ω F aux_sym_8840 *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.aux_sym_2786 β)))) +
        (M.par β * a + M.par (S.aux_sym_2786 β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.aux_sym_2786 β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold auxDef_2408
    have hw : algebraMap Ω F aux_sym_8840 ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have h_step_32359 : ∀ y'' ∈ ({y, y'} : Set (aux_sym_9762 Ω F)), M.Over y'' β →
      2 * c * X.aux_sym_81 y'' (auxDef_2408 X M β * η) = aux_sym_8840 * (δ + y''.val (M.par β * a + M.par (S.aux_sym_2786 β) * a')) := by
    intro y'' h_step_23510 h_step_18509
    have h1 := hres y'' h_step_23510 1 (by simpa using y''.aux_sym_1816 hC.fld_124 1)
    have h3 := hres y'' h_step_23510 _ (h_step_32639.1 y'' h_step_18509)
    rw [y''.aux_lem_319 hC] at h1
    rw [h_step_19185, (hC.fld_2548 Ω F X y'' _ 0 aux_sym_8840).2, (hC.fld_2548 Ω F X y'' _ _ 0).1,
      (hC.fld_2548 Ω F X y'' _ 0 δ).2]
    linear_combination aux_sym_8840 * δ * h1 + aux_sym_8840 * h3
  have hR := h_step_32359 y (by simp) hy
  have hR' := h_step_32359 y' (by simp) hy'
  have hμ := aux_sym_1515 _ h_step_32639 ⟨a, ha, a', ha', rfl⟩
  have e1 : X.aux_sym_81 y (auxDef_2408 X M β * η) = aux_sym_8840 * (δ + y.val (M.par β * a + M.par (S.aux_sym_2786 β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.aux_sym_81 y' (auxDef_2408 X M β * η) =
      aux_sym_8840 * (δ + y'.val (M.par β * a + M.par (S.aux_sym_2786 β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.aux_sym_81 y (auxDef_2408 X M β * η) + X.aux_sym_81 y' (auxDef_2408 X M β * η)) =
      -(aux_sym_8840 * (y.val (M.par β * a + M.par (S.aux_sym_2786 β) * a') + y'.val (M.par β * a + M.par (S.aux_sym_2786 β) * a'))) /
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

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs3628
