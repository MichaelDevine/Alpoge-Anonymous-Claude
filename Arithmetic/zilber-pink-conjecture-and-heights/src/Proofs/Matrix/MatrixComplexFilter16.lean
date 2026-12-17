import Proofs.NumberField.NumberFieldMvpolyMatrix124
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixSubmoduleLinearMapLe12
import Proofs.Matrix.MatrixDetComplexEq43
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open NormedSpace (exp)
variable {D : AuxStruct54} {g g' : aux_sym_5046 D.n ℝ} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_6407 : N.auxDef_13518 := N.MatrixDetNs35.aux_sym_1032 aux_lem_6194 aux_lem_11768
theorem aux_eq_lem_13605 (g g' : aux_sym_5046 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem aux_eq_lem_5421 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← aux_eq_lem_13605, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem aux_lem_24750 (a : AuxNs120 D g) : AuxNs120 D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (aux_eq_lem_5421 (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (aux_sym_135 v) = ad D.L ℂ (g.map ofReal *ᵥ aux_sym_135 v) * g.map ofReal := fun v => by
    rw [← eq_of_matrix_lem_759, complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_13605, ← aux_eq_lem_13605, a.2]
  rw [show x = aux_sym_135 (fun i => (x i).re) + I • aux_sym_135 fun i => (x i).im from funext fun i => by simp [aux_sym_135, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_8511, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem aux_lem_4067 (a : aux_sym_4497 D g) (hy : y ∈ D.X) : complexDef_122 D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [eq_of_matrix_lem_759, sub_self, mulVec_zero]⟩
theorem aux_sym_6450 (h : aux_sym_4497 D g) (h' : aux_sym_4497 D g') : aux_sym_4497 D (g * g') :=
  ⟨N.MatrixDetNs5.aux_sym_2164 h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem aux_eq_lem_9659 (hy : y ∈ D.X) : ∃ g g', aux_sym_4497 D g ∧ aux_sym_4497 D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (aux_lem_25823 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, exp_mem_lem_10 D Y, exp_mem_lem_10 D (-Y), by rw [aux_eq_lem_14178]; exact exp_eq_lem_88 _, e.symm⟩
theorem aux_lem_27576 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : aux_sym_4497 D (aux_sym_7426 ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem aux_lem_1278 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) : aux_sym_4497 D (aux_sym_7426 ℝ γ⁻¹) :=
  inv_eq_right_inv (aux_eq_lem_10532 (R := ℝ) γ).1 ▸ aux_sym_10665.P.aux_lem_2217 (aux_lem_27576 h)
theorem eq_of_complex_lem_560 {G G' : aux_sym_5046 D.n ℂ} (a : AuxNs120 D G) (e : G * G' = 1) (Z : aux_sym_3583 D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [AuxStruct54.e2, AuxStruct54.e2, aux_sym_10576.aux_eq_lem_13733 a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem aux_le_lem_10202 {n : ℕ} {M : aux_sym_5046 n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : aux_sym_3583 n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem eq_of_complex_finset_lem {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : H.complexNormFinsetDef_15 D θ 𝒯 (aux_sym_47 γ y) = H.complexNormFinsetDef_15 D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.complexNormFinsetDef_15, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end aux_sym_6671.Z.aux_sym_4567
