import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Matrix.MatrixLinearMapComplexIff2
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs
import Proofs.Matrix.MatrixLinearMapAlgHomIff

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldPolyNs7

variable {G : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem eq_of_matrix_complex_lem_225 {Ω : Matrix (Fin G) (Fin G) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin G)) :
    matrixComplexDef_130 Ω a = ex ((4 : ℕ) ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) • aux_sym_7047 4 Ω (aux_sym_5201 Ω a) := by
  rw [← h.aux_eq_lem_3278]
  funext i
  exact aux_eq_lem_13289 h _ i

theorem mem_of_complex_lem_63 (W : AuxNs3983 G 1 Γ) {a a' : V (Fin G)} {κ : ℂ}
    (e : matrixComplexDef_130 W.Ω a = κ • matrixComplexDef_130 W.Ω a') : a - a' ∈ W.auxDef_170 := by
  have E := aux_lem_1779 W.aux_sym_5808 (by decide : Even 4) four_ne_zero
  rw [eq_of_matrix_complex_lem_225 W.aux_sym_5808, eq_of_matrix_complex_lem_225 W.aux_sym_5808, smul_smul] at e
  obtain ⟨l, hl⟩ := iff_of_matrix_complex_lem_5.1 ((E.fibre (aux_sym_5201 W.Ω a) (aux_sym_5201 W.Ω a')).1
    ⟨_, by rw [mul_smul, ← e, inv_smul_smul₀ (aux_sym_6445.aux_ne_zero_lem_866 _)]⟩)
  obtain ⟨P, hP⟩ := W.aux_sym_5808.aux_lem_29120
  rw [← hP, ← map_sub, P.injective.eq_iff] at hl
  refine AuxNs3983.aux_iff_lem_123.2 ⟨auxDef_9362 l, ?_, by rw [aux_eq_lem_2621, hl]⟩
  simpa using W.exponent _ (aux_mem_lem_1041 l)

end NumberFieldPolyNs7

open NumberFieldPolyNs7 in
theorem aux_sym_1592 : auxDef_13861 := by
  intro G Γ W σ b b' hk
  obtain ⟨d, -, hd⟩ := hk
  have form (i) : AuxNs3529 W.Ω W.lattice (4 ^ 2) (matrixComplexDef_182 4 W.Ω i) :=
    AuxNs6624.aux_lem_15596 four_ne_zero (by decide) i
  have fwd (c) (hs : W.auxDef_8468 σ b c) : aux_sym_5167.aux_sym_6953.AuxNs108.auxDef_8468 (matrixComplexDef_130 W.Ω) σ.1 b c := by
    obtain ⟨κ, -, hκ⟩ := hs 4 four_ne_zero (by decide)
    refine ⟨κ * d, funext fun i => ?_⟩
    have aux_sym_7140 : AuxNs3529 W.Ω W.lattice (4 ^ 2) (d • matrixComplexDef_182 4 W.Ω i) :=
      (matrixSubmoduleComplexDef_3 W.Ω W.lattice (4 ^ 2)).smul_mem d (form i)
    have k := hκ _ _ (form i) aux_sym_7140 (hd i)
    simp only [Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [k]
    ring
  refine ⟨fwd b', fun ⟨aux_sym_6518, h₀⟩ => ?_⟩
  obtain ⟨c, hc⟩ := aux_sym_1309 aux_sym_4753 G 1 Γ W σ b
  obtain ⟨κ₁, h₁⟩ := fwd c hc
  obtain ⟨i, hi⟩ := (aux_sym_6098 G 1 Γ W 4 four_ne_zero (by decide)).2.1 b
  have h_step_34562 : aux_sym_6518 ≠ 0 := by
    rintro rfl
    have k := congrFun h₀ i
    simp only [zero_smul, Pi.zero_apply, map_eq_zero] at k
    exact hi k
  have e : matrixComplexDef_130 W.Ω b' = (aux_sym_6518⁻¹ * κ₁) • matrixComplexDef_130 W.Ω c := by
    rw [mul_smul, ← h₁, h₀, inv_smul_smul₀ h_step_34562]
  refine ((aux_sym_10546 aux_sym_4753 G 1 Γ W σ).1 b c b b' hc (by rw [sub_self]; exact zero_mem _)).2 ?_
  exact mem_of_complex_lem_63 W e

end AuxNs4304.AuxNs108
