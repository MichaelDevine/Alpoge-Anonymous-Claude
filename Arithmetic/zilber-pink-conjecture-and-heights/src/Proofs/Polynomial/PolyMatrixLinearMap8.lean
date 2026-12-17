import Proofs.IntermediateField.IntermediateFieldPolyMatrix40
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly104
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.H
open Polynomial Finset Matrix AuxStruct54 aux_sym_6671.L
variable {n : ℕ} {L : MatrixSumStruct n} {S : Finset ℂ} {P : ℚ[X]}
theorem aux_lem_4406 (sp : AuxNs5964.auxDef_13919) (aux_sym_1524 : AuxNs5964.detNormAevalDef) : polyFinrankDef_4 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' aux_sym_4537 h₀ h ⟨aux_sym_3759, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, AuxNs742 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ aux_sym_676 δ, ‖b‖ = 1 := fun δ h =>
    have := aux_sym_1524 D x aux_sym_4537.1.1 δ h.1.1 h.2.1 ((aux_lem_31391 (W := LinearMap.eqLocus (toLin' (aux_sym_4062 δ)) LinearMap.id)).2
      (fun a m => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (h.2.2 a m))) aux_sym_4537.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨aux_lem_8853 _, aeval_iff_lem_4.1 m⟩)⟩
  have aux_sym_10448 : ∀ {g : aux_sym_5046 D.n ℚ} {v : aux_sym_3583 D.n ℂ} {b : ℂ} (N : ℕ), aux_sym_8633 ℂ g *ᵥ v = b • v → aux_sym_8633 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_51 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun aux_sym_10678 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (aux_lem_3426 s).den aux_decl_371 aux_lem_14485 (R := N) card_le_lem_426 aux_sym_3759 (fun i j => by
    have := congrArg (fun B : aux_sym_5046 D.n ℚ => (B i j : ℂ)) hA
    simp only [aux_sym_7836.aux_sym_3395, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ aux_lem_21022 _) fun b m => by
      obtain ⟨v, v0, e⟩ := complex_ne_zero_lem_53 m
      exact ⟨aux_lem_24688 (hA ▸ aux_lem_15630 A) (aux_sym_10448 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x aux_sym_4537
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ aux_sym_676 δ₀, ∃ a : ℂ, aux_decl_528 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, aux_sym_8633 ℂ δ₀ *ᵥ v = b • v → aux_sym_8633 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := aux_sym_1247 δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := complex_ne_zero_lem_53 m
    exact ⟨r, aux_lem_24688 i (aux_sym_10448 N' (hr v e)) v0, (a δ h).2 r ((aux_lem_3426 (a δ h).1).aux_sym_208 (hr v e) v0), hr⟩
  choose Z aux_sym_5944 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => aux_sym_10448 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => aux_sym_10448 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 aux_sym_10678, h.2.1, of Z, of Z', Matrix.ext fun i j => (aux_sym_5944 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end aux_sym_6671.aux_sym_4504.H
