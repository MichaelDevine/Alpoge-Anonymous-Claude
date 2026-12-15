module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart15
public import Proofs.MatrixLinear.CorollariesZmodEqPrime
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart47
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart2
public import Proofs.ArtinGalois.CorollariesArtinGaloisMemPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMem
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart39

@[expose] public section

namespace Corollaries

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma abelian_heights_eq_of_matrix_zmod_lem_10 (matrix_linear_eq_zero_lem_1192 : IsZmodPropPred20 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : matrixZmodZmodDef_6 e e' f = M := by
  ext i j
  have := congrFun (matrix_linear_eq_zero_lem_1192.1 ((abelian_heights_eq_of_zmod_lem_10 (e₁ := e) matrix_linear_eq_zero_lem_1192 f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma abelian_heights_eq_lem_2938 (matrix_linear_eq_zero_lem_1192 : IsZmodPropPred20 W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    matrixZmodZmodDef_6 e e' (-f) = -matrixZmodZmodDef_6 e e' f := by
  refine abelian_heights_eq_of_matrix_zmod_lem_10 matrix_linear_eq_zero_lem_1192 _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, abelian_heights_eq_of_zmod_lem_10 matrix_linear_eq_zero_lem_1192, AddMonoidHom.neg_apply]

end Helpers

theorem abelian_heights_prop_of_prime_lem_12 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (prop_fld_1748 : 5 ≤ p) (hcong : IsCoreArithmeticPropPred94 W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 (W₁.map σ) L₁) (hL₂ : IsAbelianHeightsEqPred336 (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ convexMeasureDef_76 L₁ L₂) (hα0 : α ≠ 0) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred54 W₁ σ)
    (h_eq_hyp_6070 : IsMatrixZmodExistsPred4 W₁ p) : IsAbelianHeightsExistsPred86 W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, h_ne_zero_hyp_1132, hgen⟩ := core_arithmetic_eq_lem_22316 (abs_eq_lem_1044 L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have h_step_hyp_63322 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (abelian_heights_mem_lem_140 τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (abelian_heights_mem_lem_140 τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_ne_zero_hyp_1132 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := zmod_exists_of_prime_lem_6 hU hF W₁ W₂ hΔ₁ h_ne_zero_hyp_408 σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := abelian_heights_eq_lem_2616 hF hL₁ hL₂ hβ₀
  have hu0 : matrixZmodZmodDef_6 e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((abelian_heights_iff_lem_84 hF hL₁ hL₂ he₁ hΨ).1
      ((abelian_heights_iff_lem_94 he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ h_ne_zero_hyp_1132 (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → matrixZmodZmodDef_6 e₁ e₂ Ψ * matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          matrixZmodZmodDef_6 e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -matrixZmodZmodDef_6 e₁ e₂ Ψ * matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          matrixZmodZmodDef_6 e₁ e₂ Ψ) := by
    intro τ hτ
    have h_step_hyp_33298 := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have h_le_hyp_12496 : ∀ z, Ψ (matrixMatrixDef_236 (W₁.map σ) L₁ z) = matrixMatrixDef_236 (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact abelian_heights_prop_lem_354 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_step_hyp_33298 hβ₀ hΨ h_le_hyp_12496
    · intro h
      have h_le_hyp_12496 : ∀ z, (-Ψ) (matrixMatrixDef_236 (W₁.map σ) L₁ z) =
          matrixMatrixDef_236 (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (abelianHeightsDef_606 hF hL₂) (β₀ * z)).symm
      have := abelian_heights_prop_lem_354 hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ h_step_hyp_33298 hβ₀ hΨ h_le_hyp_12496
      rwa [abelian_heights_eq_lem_2938 he₂] at this
  obtain ⟨e, he, h_step_hyp_5142⟩ := matrix_zmod_exists_of_prime_lem hU hF W₁ hΔ₁ σ hp h_eq_hyp_6070
  have hQP :
      matrixZmodZmodDef_6 e₁ e (AddMonoidHom.id _) * matrixZmodZmodDef_6 e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← abelian_heights_eq_of_zmod_lem_8 he₁ he]
    exact abelian_heights_eq_of_matrix_zmod_lem_10 he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (matrixZmodZmodDef_6 e₁ e₂ Ψ)
      ((matrixZmodZmodDef_6 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        matrixZmodZmodDef_6 e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, prop_fld_1744, h_step_hyp_54162, hact⟩ := h_step_hyp_5142 g
    have hR : matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_hyp_54162)) =
        matrixZmodZmodDef_6 e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          matrixZmodZmodDef_6 e₁ e (AddMonoidHom.id _) := by
      have h1 : IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_hyp_54162) = (AddMonoidHom.id _).comp
          ((IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) prop_fld_1744).comp (AddMonoidHom.id _)) := rfl
      rw [h1, abelian_heights_eq_of_zmod_lem_8 he he₁, abelian_heights_eq_of_zmod_lem_8 he he,
        abelian_heights_eq_of_matrix_zmod_lem_10 he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ h_step_hyp_54162))
    set u := matrixZmodZmodDef_6 e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases h_step_hyp_63322 τ h_step_hyp_54162 with h | h
    · have h' := (hrel τ h_step_hyp_54162).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ h_step_hyp_54162).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := zmod_eq_of_matrix_prime_lem_6 hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have h_le_hyp_11598 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have h_step_hyp_11800 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases h_step_hyp_63322 τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := matrixZmodZmodDef_6 e₁ e₁ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have h_le_hyp_2010 : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have h_step_hyp_14068 : R = 0 := (smul_eq_zero.1 h_le_hyp_2010).resolve_left (mul_ne_zero h_le_hyp_11598 hc0)
    have det_exists_lem_30 := (abelian_heights_iff_lem_94 he₁ _).1 h_step_hyp_14068 (Pi.single 0 1)
    have matrix_linear_exists_lem_288 : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact inj_eq_lem_336 (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [det_exists_lem_30, map_zero])
    have := congrFun (he₁.1 matrix_linear_exists_lem_288) 0
    simp at this
  have halg := abelian_heights_prop_lem_558 hU hF F W₁ W₂ σ β₀ hΔ₁ h_ne_zero_hyp_408 ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (artin_galois_mem_lem_874 σ halg h_step_hyp_11800)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact h_ne_zero_hyp_1132 (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end Corollaries
