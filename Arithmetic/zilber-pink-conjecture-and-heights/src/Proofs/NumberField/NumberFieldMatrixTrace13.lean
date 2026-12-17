import Proofs.NumberField.NumberFieldMatrixSubmoduleEq15
import Proofs.NumberField.NumberFieldMatrixTraceMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (aux_sym_10014 aux_sym_9860)
open aux_sym_2859 (aux_decl_845 aux_sym_3395)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem approx {ι : Type} [Fintype ι] [DecidableEq ι] (X : ℕ → Matrix ι ι ℤ) (U : Set (Matrix ι ι ℚ))
    (h : ∀ x, (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Matrix ι ι ℚ →ₗ[ℚ] Matrix κ κ ℚ) (W : Submodule ℚ _) (e : ℕ), 0 < e →
      (∀ L : ℕ, 0 < L → ∃ w ∈ W, ∃ z, (e : ℚ) • φ (aux_sym_3395 (X L)) = w + aux_sym_3395 ((L : ℤ) • z)) → φ x ∈ W) → x ∈ U) :
    ∃ e : ℕ, 0 < e ∧ ∀ L : ℕ, 0 < L → ∃ y, aux_sym_3395 y ∈ U ∧ aux_sym_2859.AuxNs1940 L (X (e * L)) y := by
  obtain ⟨S, hS, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ)
    {B : Matrix ι ι ℤ | ∀ L : ℕ, 0 < L → (L : ℤ) ∣ (B * X L).trace}).1 (IsNoetherian.noetherian _)
  obtain ⟨n, n0, k⟩ := (aux_sym_2859.aux_sym_5270 ι).1 S
  refine ⟨n, n0, fun L h_step_43083 => ?_⟩
  obtain ⟨y, h1, h2⟩ := k L (X (n * L)) fun B hB => by exact_mod_cast hS hB (n * L) (by positivity)
  refine ⟨y, h _ fun κ _ _ φ W m m0 H => (aux_sym_2859.matrix_eq_of_submodule_lem_2 W).le fun b hb => ?_, h2⟩
  obtain ⟨d, c, d0, hc⟩ := aux_sym_2859.aux_lem_18546 b
  let f := traceLinearMap κ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (aux_sym_3395 c) ∘ₗ ((m : ℚ) • φ)
  obtain ⟨a, B, a0, hB⟩ := aux_sym_2859.aux_lem_18546 (of fun j i => f (single i j 1))
  have t : ∀ x, ((B * x).trace : ℚ) = a * (aux_sym_3395 c * (m : ℚ) • φ (aux_sym_3395 x)).trace := fun x => by
    rw [← aux_sym_2859.aux_eq_lem_14840, aux_sym_2859.aux_eq_lem_7136, ← hB, Matrix.smul_mul, trace_smul]
    exact congrArg _ ((aux_sym_2859.aux_lem_11449 (RingHom.id ℚ) _ _).trans (aux_sym_2859.aux_sym_441 f _).symm)
  have := t y
  rw [show (B * y).trace = 0 from (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι ℤ ℤ ∘ₗ
    LinearMap.mulRight ℤ y))).2 h1 (e ▸ Submodule.subset_span fun L h_step_43083 => by
      obtain ⟨w, hw, z, hz⟩ := H L h_step_43083
      refine ⟨a * (c * z).trace, Int.cast_injective (α := ℚ) ?_⟩
      rw [t, hz, mul_add, trace_add, ← aux_sym_2859.aux_eq_lem_7136, aux_sym_2859.aux_eq_lem_14840, ← hc, Matrix.smul_mul, trace_smul, hb w hw,
        Matrix.mul_smul, trace_smul]
      simp [mul_left_comm]), ← hc, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_mul_comm] at this
  simpa [a0.ne', d0.ne', m0.ne'] using this

abbrev aux_sym_187 (g r : ℕ) : Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | auxDef_2505 A}

theorem aux_iff_lem_512 (aux_sym_8362 : finrankComplexIInfDef) (A : AuxNs196 (g + r) ℚ) : A ∈ aux_sym_187 g r ↔ auxDef_2505 A := by
  obtain ⟨𝔭, h, -⟩ := (aux_sym_8362 g r).2.1
  rw [aux_sym_187, show {A : AuxNs196 (g + r) ℚ | auxDef_2505 A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]

theorem aux_lem_18609 {α A : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (hA : auxDef_2505 A) : auxDef_2505 (α * A * α⁻¹) := by
  have u := SymplecticGroup.symplectic_det h.1
  obtain ⟨sp, c, hc⟩ := hA
  refine ⟨?_, c, fun j => ?_⟩
  · have s := SymplecticGroup.mem_iff'.1 h.1
    have e1 : αᵀ * J _ ℚ = J _ ℚ * α⁻¹ := by rw [← mul_nonsing_inv_cancel_right α (αᵀ * _) u, s]
    have e2 : J _ ℚ * α = α⁻¹ᵀ * J _ ℚ := by
      conv_rhs => rw [← s, mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ u, transpose_one, one_mul]
    rw [aux_sym_2941, transpose_mul, transpose_mul, mul_assoc, mul_assoc, e1, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), e2,
      mul_assoc α⁻¹ᵀ, mul_assoc α⁻¹ᵀ, ← mul_assoc Aᵀ, ← mul_add, ← add_mul, show Aᵀ * J _ ℚ + J _ ℚ * A = 0 from sp, zero_mul, mul_zero]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, show α⁻¹ *ᵥ low ℚ g j = low ℚ g j by
      conv_lhs => rw [← h.2 j, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec], hc, mulVec_smul, h.2]

theorem aux_lem_9751 (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) {𝔪 h_step_6904 : Lie (g + r)} (c : aux_sym_8668 α 𝔪 h_step_6904) :
    aux_sym_8668 α (𝔪.normalizer ⊓ aux_sym_187 g r) (h_step_6904.normalizer ⊓ aux_sym_187 g r) := fun A => by
  have u := SymplecticGroup.symplectic_det h.1
  have e : ∀ B, α * A * α⁻¹ * (α * B * α⁻¹) - α * B * α⁻¹ * (α * A * α⁻¹) = α * (A * B - B * A) * α⁻¹ := fun B => by
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul]
  simp only [LieSubalgebra.mem_inf, aux_iff_lem_794, aux_iff_lem_512 aux_sym_8362]
  refine and_congr ⟨fun H B hB => ?_, fun H B hB => (c _).2 (e B ▸ H _ ((c B).1 hB))⟩ ⟨aux_lem_18609 h, fun H => ?_⟩
  · obtain ⟨B, rfl⟩ : ∃ B', α * B' * α⁻¹ = B := ⟨α⁻¹ * B * α, by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]⟩
    exact e B ▸ (c _).1 (H B ((c B).2 hB))
  · simpa only [mul_assoc, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_left _ _ u, nonsing_inv_mul _ u, mul_one]
      using aux_lem_18609 (aux_sym_4723 g r α h).1 H

theorem aux_decl_166 (x : Ext) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {𝔲 : Sub r} (aux_sym_4960 : aux_sym_9860 𝔲) : ∃ v s U L, s.IsSymm ∧
    AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) U L ∧ aux_sym_8668 (aux_sym_175 1 v s) (aux_sym_2974 𝔲 T) (mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) U L) := by
  obtain ⟨f, -, -, ⟨m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩, -⟩ := x
  obtain ⟨v, s, hs, hw⟩ := (aux_sym_6905 g r T hT).1
  have h1 := ((aux_sym_3185 g r T hT).2.2.2 _ (aux_lem_4942 aux_sym_1112 v hs)).1
  have c := (aux_sym_4723 g r _ (aux_lem_4942 aux_sym_1112 v hs)).2.2.1 𝔲 T hT
  rw [← (aux_eq_lem_8636 aux_sym_9946 f.hL2 hT v hs h1).1]
  generalize complexDef_601 (aux_sym_175 1 v s) T = T₁ at h1 c hw
  obtain ⟨t, -, q, -⟩ := (aux_sym_6905 g r T₁ h1).2.2.1 _ ((aux_sym_8362 g r).2.2 T₁ h1).1.2.1 (LieSubalgebra.le_normalizer _ hw)
  replace q := q hw
  rw [(aux_sym_6905 g r T₁ h1).2.2.2 hw] at t q
  generalize aux_decl_233 (aux_sym_2832.aux_decl_364 T₁) = U at t q
  generalize aux_decl_287 (aux_sym_2832.aux_decl_364 T₁) = L at t q
  have t' : AuxNs2322 (aux_sym_9078.aux_decl_364 (aux_sym_358 T₁)) U (L ⊔ 𝔲) := ⟨t.1, fun S hS => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hS
    exact (t.2.1 a ha).add (aux_sym_4960 b hb), t.2.2.1, fun v aux_sym_6589 w hw => Submodule.mem_sup_left (t.2.2.2 v aux_sym_6589 w hw)⟩
  have a := ((m1 g r).2.2.2 true _ _ _ t).1
  have b := ((m1 g r).2.2.2 true _ _ _ t').1
  suffices e : aux_sym_2974 𝔲 T₁ = mk true (aux_sym_9078.aux_decl_364 (aux_sym_358 T₁)) U (L ⊔ 𝔲) from ⟨v, s, U, _, hs, t', e ▸ c⟩
  refine le_antisymm (sup_le (q.trans_le fun A hA => ?_) fun A hA => ?_) fun A hA => ?_
  · obtain ⟨c, h, m, hm, w, hw, S, hS, e⟩ := (a A).1 hA
    exact (b A).2 ⟨c, h, m, hm, w, hw, S, Submodule.mem_sup_left hS, e⟩
  · obtain ⟨S, hS, e⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (b A).2 ⟨0, by simp, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_right hS, e⟩
  · obtain ⟨c, h, m, hm, w, hw, S, hS, rfl⟩ := (b A).1 hA
    obtain ⟨R, hR, S', hS', rfl⟩ := Submodule.mem_sup.1 hS
    have := ((m1 g r).1 ℚ c 0 1 m 0 w 0 R S').1
    simp only [one_smul, add_zero, mul_zero] at this
    exact this ▸ add_mem (le_sup_left (a := aux_sym_2832.aux_decl_364 T₁) (q.ge ((a _).2 ⟨c, h, m, hm, w, hw, R, hR, rfl⟩)))
      (le_sup_right (b := aux_decl_215 g 𝔲) (((m1 g r).2.2.1 𝔲 _).2 ⟨S', hS', rfl⟩))

theorem aux_lem_25848 (x : Ext) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {𝔲 : Sub r} (aux_sym_4960 : aux_sym_9860 𝔲) {𝔩} (hl : AuxNs85 𝔩 (aux_sym_358 T)) (A) :
    (A ∈ aux_sym_10014 𝔲 T → auxDef_2505 A ∧ (∀ Y ∈ aux_sym_216 (aux_sym_2974 𝔲 T), A * Y - Y * A ∈ aux_sym_216 (aux_sym_2974 𝔲 T)) ∧ ∃ b ∈ 𝔩, aux_sym_8626 A - b ∈ aux_decl_845 (-aux_sym_822 (aux_sym_358 T))) ∧
    (auxDef_2505 A → (∀ Y ∈ aux_sym_216 (aux_sym_2974 𝔲 T), A * Y - Y * A ∈ aux_sym_2974 𝔲 T) → (∃ b ∈ 𝔩, aux_sym_8626 A - b ∈ aux_decl_845 (-aux_sym_822 (aux_sym_358 T))) → A ∈ aux_sym_10014 𝔲 T) := by
  obtain ⟨v, s, U, L, hs, t, c⟩ := aux_decl_166 x hT aux_sym_4960
  have aux_sym_1247 := aux_sym_1047 x g r _ 𝔩 U L hl t
  obtain ⟨f, -, -, ⟨m1, aux_sym_1112, -, -, aux_sym_8362, aux_sym_4723, -⟩, -⟩ := x
  have aux_sym_9366 := aux_lem_4942 aux_sym_1112 v hs
  have u := SymplecticGroup.symplectic_det aux_sym_9366.1
  have aux_sym_9551 := fun c a v S => ((m1 g r).1 ℚ c 0 0 a 0 v 0 S 0).2.2.1
  have aux_sym_1028 := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  have mem := ((m1 g r).2.2.2 true _ _ _ t).1
  have dec : ∀ A, auxDef_2505 A → ∃ c w S, aux_sym_2941 (aux_sym_8626 A) ∧ aux_sym_175 1 v s * A * (aux_sym_175 1 v s)⁻¹ = aux_sym_241 c (aux_sym_8626 A) w S := fun A h => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (aux_iff_lem_698 m1 aux_sym_8362 A).1 ((aux_iff_lem_512 aux_sym_8362 A).2 h)
    rw [aux_sym_9551]
    exact ⟨_, _, _, sp, aux_eq_lem_14650 aux_sym_1112 v hs c w S sp⟩
  have pm := (((aux_sym_8362 g r).2.2 T hT).2.2.2.2.2 𝔲 aux_sym_4960).1.2.1
  have pb : ∀ A B : AuxNs196 (g + r) ℚ, auxDef_2505 A → auxDef_2505 B → aux_sym_8626 (A * B - B * A) = aux_sym_8626 A * aux_sym_8626 B - aux_sym_8626 B * aux_sym_8626 A := fun A B a b => by
    obtain ⟨c, a, w, S, sp, -, rfl⟩ := (aux_iff_lem_698 m1 aux_sym_8362 A).1 ((aux_iff_lem_512 aux_sym_8362 A).2 a)
    obtain ⟨c, a, w, S, h_step_34343, -, rfl⟩ := (aux_iff_lem_698 m1 aux_sym_8362 B).1 ((aux_iff_lem_512 aux_sym_8362 B).2 b)
    rw [aux_sym_1028 _ _ _ _ _ _ _ _ sp h_step_34343, aux_sym_9551, aux_sym_9551, aux_sym_9551]
  have lift : ∀ c, ∀ a ∈ aux_sym_9078.aux_decl_364 (aux_sym_358 T), ∀ w ∈ U, ∃ B ∈ aux_sym_2974 𝔲 T, aux_sym_8626 B = a ∧ aux_sym_175 1 v s * B * (aux_sym_175 1 v s)⁻¹ = aux_sym_241 c a w 0 := by
    intro d a ha w hw
    have e : aux_sym_175 1 v s * ((aux_sym_175 1 v s)⁻¹ * aux_sym_241 d a w 0 * aux_sym_175 1 v s) * (aux_sym_175 1 v s)⁻¹ = aux_sym_241 d a w 0 := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    have h := (c _).2 (e.symm ▸ (mem _).2 ⟨d, by simp, a, ha, w, hw, 0, zero_mem _, rfl⟩)
    obtain ⟨_, _, _, -, e'⟩ := dec _ (pm _ h)
    exact ⟨_, h, (aux_sym_9551 _ _ _ _).symm.trans ((congrArg aux_sym_8626 (e'.symm.trans e)).trans (aux_sym_9551 _ _ _ _)), e⟩
  refine ⟨fun h => ?_, fun p H no => (aux_lem_9751 aux_sym_8362 aux_sym_4723 aux_sym_9366 c A).2 ((aux_sym_1247 _).2 ?_)⟩
  · have p := (aux_iff_lem_512 aux_sym_8362 A).1 h.2
    obtain ⟨_, a, _, -, _, -, e, -, ⟨b, hb, no⟩, -⟩ := (aux_sym_1247 _).1 ((aux_lem_9751 aux_sym_8362 aux_sym_4723 aux_sym_9366 c A).1 h)
    obtain ⟨_, _, _, -, e'⟩ := dec A p
    obtain rfl : aux_sym_8626 A = a := (aux_sym_9551 _ _ _ _).symm.trans ((congrArg aux_sym_8626 (e'.symm.trans e)).trans (aux_sym_9551 _ _ _ _))
    refine ⟨p, fun Y hY => ⟨(aux_iff_lem_794 _ _).1 h.1 Y hY.1, Submodule.subset_span ?_⟩, b, hb, no⟩
    obtain ⟨B, hB, rfl, -⟩ := lift 0 b (hl.2.1 hb) 0 (zero_mem _)
    refine ⟨B, hB, Y, hY.1, ?_⟩
    obtain ⟨_, _, _, -, e⟩ := dec Y (pm Y hY.1)
    obtain ⟨_, -, y, hy, _, -, _, -, e'⟩ := (mem _).1 ((c Y).1 hY.1)
    obtain rfl : aux_sym_8626 Y = y := (aux_sym_9551 _ _ _ _).symm.trans ((congrArg aux_sym_8626 (e.symm.trans e')).trans (aux_sym_9551 _ _ _ _))
    rw [pb _ _ p (pm Y hY.1), pb _ _ (pm B hB) (pm Y hY.1)]
    linear_combination (norm := noncomm_ring) -(aux_iff_lem_1634 f (τ := aux_sym_358 T) hT.2 _).1 no _ hy
  · obtain ⟨d, w, S, sp, e⟩ := dec A p
    replace H : ∀ c' : ℚ, ∀ w' ∈ U, aux_sym_8626 A * w' - (0 : AuxNs196 g ℚ) * w + c' • w - d • w' ∈ U ∧ aux_sym_6869 w w' + (2 * c') • S - (2 * d) • 0 ∈ L := by
      intro c' w' hw'
      obtain ⟨Y, hY, p0, e'⟩ := lift c' 0 (zero_mem _) w' hw'
      have := (c _).1 (H Y ⟨hY, p0 ▸ zero_mem _⟩)
      rw [show aux_sym_175 1 v s * (A * Y - Y * A) * (aux_sym_175 1 v s)⁻¹ = aux_sym_241 d (aux_sym_8626 A) w S * aux_sym_241 c' 0 w' 0 - aux_sym_241 c' 0 w' 0 * aux_sym_241 d (aux_sym_8626 A) w S by
        simp only [← e, ← e', mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_sub, sub_mul],
        aux_sym_1028 _ _ _ _ _ _ _ _ sp (t.1 0 (zero_mem _))] at this
      obtain ⟨_, -, _, -, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, -, e2, aux_sym_7858⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨e2 ▸ h2, aux_sym_7858 ▸ h3⟩
    obtain ⟨h1, h2⟩ := H 1 0 (zero_mem _)
    refine ⟨d, _, w, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [aux_sym_6869] using h2), e, sp, no, fun w' hw => ?_⟩
    simpa using add_mem (H 0 w' hw).1 (U.smul_mem d hw)

end aux_sym_2832.aux_sym_2594
