import Proofs.CoreArithmetic.AllDegreesFormIdealNormIdealPart2
import Proofs.TensorLiouville.AllDegreesFormTensorLiouville170Part2
import Proofs.MatrixLinear.AllDegreesFormMatrixLinear1034Part2
import Proofs.MatrixLinear.AllDegreesFormMatrixLinearEqPart7
import Proofs.CoreArithmetic.AllDegreesFormLogExpLePart3

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_discr_eq_lem_2 :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]

theorem ideal_norm_ideal_discr_eq_lem :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, ideal_norm_ideal_discr_eq_lem_2]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num

theorem finrank_prop_lem (wide : IdealStruct64) (reduced : WittSubspaceNs172) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), IsFinrankLogExpLePred e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ wittSubspaceDef_1036 F := (wittSubspaceDef_454 F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = wittSubspaceDef_454 F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → wittSubspaceDef_1036 F := fun i => wittSubspaceDef_454 F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := lin_indep_sum_eq_lem x hε.ne' v
  have h_mem_hyp_2074 : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => wittSubspaceDef_454 F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (matrix_linear_eq_of_submodule_lem_144 x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with h_le_hyp_10960
  have h_le_hyp_5530 : ρ * ρ' = 36 := ideal_norm_ideal_discr_eq_lem
  have h_lt_hyp_894 : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have h_lt_hyp_2194 : 0 ≤ ρ' := by
    rw [h_le_hyp_10960, ideal_norm_ideal_discr_eq_lem_2]
    push_cast
    positivity
  have coeff_ne_zero_of_val_lem (p : 𝓞 F × 𝓞 F) (hp : wittSubspaceDef_454 F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have h_step_hyp_7594 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz h_step_hyp_21172
    obtain ⟨p, rfl⟩ := (matrix_linear_eq_of_submodule_lem_144 x ε v z).1 hz
    exact ideal_norm_ideal_discr_le_lem_6 hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (coeff_ne_zero_of_val_lem p h_step_hyp_21172)
  have h_sum_hyp_218 : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → IsSubmoduleExistsPred112 (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [h_mem_hyp_2074] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := ideal_norm_exists_of_submodule_lem x hε y hy0 hy
    exact (ideal_norm_ideal_discr_le_lem_6 hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle h_lt_hyp_2194)
  obtain ⟨b', h_eq_hyp_4730, hlen, h_step_hyp_46074⟩ := reduced (wittSubspaceDef_1036 F) _ b ρ ρ' hb h_step_hyp_7594 h_sum_hyp_218
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := ideal_norm_ideal_discr_le_lem_6 hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := matrix_linear_eq_of_lin_indep_submodule_lem_14 ψ hinj v hb b' h_eq_hyp_4730
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, matrix_linear_eq_zero_lem_1192 k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = wittSubspaceDef_454 F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (norm_le_lem_1124 x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, matrix_linear_eq_zero_lem_1192 j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := h_step_hyp_46074 c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK h_lt_hyp_894)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← h_le_hyp_5530]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := log_exp_le_lem_88 (finrank ℚ F) hd
      simpa only [mul_assoc] using this

end Arithmetic2.AllDegreesForm
