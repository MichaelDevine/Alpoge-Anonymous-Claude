module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomIff
public import Proofs.Complex.ComplexComapNeZero
public import Proofs.Matrix.MatrixZmodPrimeEq13
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEq3
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem7
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomMem
public import Proofs.Weierstrass.WeierstrassComplexEq5

@[expose] public section

namespace AuxNs3019

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma eq_of_matrix_zmod_lem_45 (aux_sym_7719 : weierstrassZmodComplexDef_5 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : weierstrassMatrixZmodDef e e' f = M := by
  ext i j
  have := congrFun (aux_sym_7719.1 ((matrix_eq_of_zmod_lem_4 (e₁ := e) aux_sym_7719 f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma aux_eq_lem_15043 (aux_sym_7719 : weierstrassZmodComplexDef_5 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    weierstrassMatrixZmodDef e e' (-f) = -weierstrassMatrixZmodDef e e' f := by
  refine eq_of_matrix_zmod_lem_45 aux_sym_7719 _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, matrix_eq_of_zmod_lem_4 aux_sym_7719, AddMonoidHom.neg_apply]

end Helpers

theorem of_weierstrass_number_field_lem_7 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (hcong : auxDef_14281 W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : weierstrassComplexDef_10 (W₁.map σ) L₁) (hL₂ : weierstrassComplexDef_10 (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ aux_decl_480 L₁ L₂) (hα0 : α ≠ 0) (aux_sym_7610 : weierstrassRingHomComplexDef_4 W₁ σ)
    (h_step_34892 : weierstrassMatrixZmodDef_4 W₁ p) : weierstrassRingHomComplexDef_5 W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, h_step_31154, hgen⟩ := ne_zero_of_complex_lem_86 (aux_sym_7610 L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have h_step_56076 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (mem_of_ring_hom_complex_lem_27 τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (mem_of_ring_hom_complex_lem_27 τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_step_31154 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := ring_hom_zmod_eq_of_weierstrass_lem hU hF W₁ W₂ hΔ₁ h_step_12010 σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := eq_of_weierstrass_complex_lem_12 hF hL₁ hL₂ hβ₀
  have hu0 : weierstrassMatrixZmodDef e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((iff_of_complex_lem_52 hF hL₁ hL₂ he₁ hΨ).1
      ((aux_iff_lem_1149 he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_step_31154 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → weierstrassMatrixZmodDef e₁ e₂ Ψ * weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          weierstrassMatrixZmodDef e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -weierstrassMatrixZmodDef e₁ e₂ Ψ * weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          weierstrassMatrixZmodDef e₁ e₂ Ψ) := by
    intro τ hτ
    have h_step_29340 := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have h_step_44832 : ∀ z, Ψ (aux_sym_8733 (W₁.map σ) L₁ z) = aux_sym_8733 (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact ring_hom_complex_lem_6 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_step_29340 hβ₀ hΨ h_step_44832
    · intro h
      have h_step_44832 : ∀ z, (-Ψ) (aux_sym_8733 (W₁.map σ) L₁ z) =
          aux_sym_8733 (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (complexDef_458 hF hL₂) (β₀ * z)).symm
      have := ring_hom_complex_lem_6 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_step_29340 hβ₀ hΨ h_step_44832
      rwa [aux_eq_lem_15043 he₂] at this
  obtain ⟨e, he, h_step_4525⟩ := matrix_ring_hom_eq_of_weierstrass_lem hU hF W₁ hΔ₁ σ hp h_step_34892
  have hQP :
      weierstrassMatrixZmodDef e₁ e (AddMonoidHom.id _) * weierstrassMatrixZmodDef e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← eq_of_weierstrass_zmod_lem_3 he₁ he]
    exact eq_of_matrix_zmod_lem_45 he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (weierstrassMatrixZmodDef e₁ e₂ Ψ)
      ((weierstrassMatrixZmodDef e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        weierstrassMatrixZmodDef e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, aux_sym_8195, h_step_47946, hact⟩ := h_step_4525 g
    have hR : weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_47946)) =
        weierstrassMatrixZmodDef e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          weierstrassMatrixZmodDef e₁ e (AddMonoidHom.id _) := by
      have h1 : auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_47946) = (AddMonoidHom.id _).comp
          ((auxDef_8265 (τ : ℂ →+* ℂ) aux_sym_8195).comp (AddMonoidHom.id _)) := rfl
      rw [h1, eq_of_weierstrass_zmod_lem_3 he he₁, eq_of_weierstrass_zmod_lem_3 he he,
        eq_of_matrix_zmod_lem_45 he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_47946))
    set u := weierstrassMatrixZmodDef e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases h_step_56076 τ h_step_47946 with h | h
    · have h' := (hrel τ h_step_47946).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ h_step_47946).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_prime_lem_3 hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have h_step_41701 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have h_step_10385 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases h_step_56076 τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := weierstrassMatrixZmodDef e₁ e₁ (auxDef_8265 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have h_step_7402 : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have h_step_12408 : R = 0 := (smul_eq_zero.1 h_step_7402).resolve_left (mul_ne_zero h_step_41701 hc0)
    have aux_sym_5181 := (aux_iff_lem_1149 he₁ _).1 h_step_12408 (Pi.single 0 1)
    have aux_sym_2202 : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact aux_injective_lem_246 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [aux_sym_5181, map_zero])
    have := congrFun (he₁.1 aux_sym_2202) 0
    simp at this
  have halg := aux_lem_24699 hU hF F W₁ W₂ σ β₀ hΔ₁ h_step_12010 ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (mem_of_number_field_ring_hom_lem_3 σ halg h_step_10385)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact h_step_31154 (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end AuxNs3019
