module
public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart2
import Proofs.CoreArithmetic.CorollariesCoreArithmeticDvdPart6

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup
  ModularForm
open scoped MatrixGroups ModularForm Pointwise

private def matrixLinearDef_610 {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : Γ' ≤ Γ)
    (f : CuspForm Γ k) : CuspForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (hle hγ)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono hle)

private lemma matrix_linear_mem_lem_1390 {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) (j : ℕ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 M) :
    upperRightHom ((j : ℝ) / h) * mapGL ℝ γ * (upperRightHom ((j : ℝ) / h))⁻¹ ∈
      (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Gamma1_mem] at hγ
  obtain ⟨h_step_hyp_49946, h_step_hyp_13094, h_step_hyp_48100⟩ := hγ
  have h_ne_zero_hyp_434 : ((h : ℤ) ^ 2) ∣ (M : ℤ) := by exact_mod_cast hM
  have h_eq_hyp_6890 : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h_step_hyp_48100
  have h_dvd_hyp_82 : (M : ℤ) ∣ γ 0 0 - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 (by simpa using h_step_hyp_49946.symm)
  have h_dvd_hyp_244 : (M : ℤ) ∣ γ 1 1 - 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ _).1 (by simpa using h_step_hyp_13094.symm)
  obtain ⟨m, hm⟩ : (h : ℤ) ^ 2 ∣ γ 1 0 := h_ne_zero_hyp_434.trans h_eq_hyp_6890
  obtain ⟨e, he⟩ : (h : ℤ) ∣ γ 1 1 - γ 0 0 := by
    have := (dvd_pow_self (h : ℤ) two_ne_zero).trans h_ne_zero_hyp_434
    have h2 := this.trans (dvd_sub h_dvd_hyp_244 h_dvd_hyp_82)
    simpa using h2
  have diff_det_eq_of_matrix_lem_6 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0 + h * m * j, γ 0 1 + e * j - m * j ^ 2;
    γ 1 0, γ 1 1 - h * m * j], by
      rw [Matrix.det_fin_two_of]
      linear_combination diff_det_eq_of_matrix_lem_6 + ((h : ℤ) * m * j) * he + (m * (j : ℤ) ^ 2 - e * j) * hm⟩
  refine Subgroup.mem_map.2 ⟨γ', ?_, ?_⟩
  · rw [Gamma0_mem]; simpa [γ'] using h_step_hyp_48100
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have h_abs_hyp_162 : ((γ 1 0 : ℤ) : ℝ) = (h : ℝ) ^ 2 * m := by exact_mod_cast hm
    have heR : ((γ 1 1 : ℤ) : ℝ) = γ 0 0 + (h : ℝ) * e := by
      rw [← sub_eq_iff_eq_add']; exact_mod_cast he
    ext i k
    rw [show ((mapGL ℝ γ' : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i k =
      ((γ' : Matrix (Fin 2) (Fin 2) ℤ) i k : ℝ) from rfl]
    fin_cases i <;> fin_cases k <;>
      simp [γ', Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mapGL_coe_matrix,
        map_apply_coe]
    all_goals try simp only [h_abs_hyp_162, heR]
    all_goals field_simp
    all_goals ring

private lemma matrix_linear_eq_lem_4020 {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (hle : Γ' ≤ Γ)
    (f : CuspForm Γ k) : ⇑(matrixLinearDef_610 hle f) = ⇑f :=
  rfl

theorem matrix_linear_ne_zero_lem_172 : IsZmodExistsPred2 := by
  rintro a M h x hM h_le_hyp_3720 ⟨f, hf⟩
  have hh : h ≠ 0 := by
    rintro rfl
    simp at h_le_hyp_3720
    omega
  have : NeZero h := ⟨hh⟩
  have hle : ∀ k : ZMod h, (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (upperRightHom ((k.val : ℝ) / h))⁻¹ •
        (Gamma0 M : Subgroup (GL (Fin 2) ℝ)) := by
    intro k g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
    exact matrix_linear_mem_lem_1390 hh h_le_hyp_3720 k.val hγ
  refine ⟨(h : ℂ)⁻¹ • ∑ k : ZMod h, ZMod.stdAddChar (-(k * x)) •
      matrixLinearDef_610 (hle k) (CuspForm.translate f (upperRightHom ((k.val : ℝ) / h))), ?_⟩
  rw [core_arithmetic_eq_lem_9816 M h f a x hM hf]
  have hcoe : ∀ G : ZMod h → CuspForm (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2,
      ⇑(∑ k, G k) = ∑ k, ⇑(G k) := fun G ↦
    map_sum (FunLike.coeAddMonoidHom (CuspForm (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) 2) ℍ ℂ) G _
  rw [FunLike.coe_smul, hcoe]
  simp only [FunLike.coe_smul, matrix_linear_eq_lem_4020]
  rfl

end Corollaries
