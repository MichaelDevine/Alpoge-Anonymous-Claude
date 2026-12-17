import Proofs.MvPolynomial.MvpolyMatrixSubmodule18
import Proofs.Norm.NormExpLog2
import Proofs.Matrix.MatrixDetTraceEq5

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix AuxNs1214
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_33185 (h1 : AuxNs382) (h3 : aux_sym_6390) (h5 : aux_sym_3740) : submoduleDef_53 := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 4) * Fintype.card (aux_sym_6975 g × aux_sym_6975 g), aux_sym_3620.aux_sym_10407 hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N h_step_39911 h_step_32601 hle aux_sym_8526 h_step_31583 hN
  obtain ⟨hcc, -, hQ, aux_sym_6395, -⟩ := (h1 g).1 τ h_step_39911.1
  obtain ⟨P, hP⟩ := aux_lem_159 _ hQ
  have h_step_28935 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at aux_sym_6395
    exact IsUnit.of_mul_eq_one_right _ aux_sym_6395
  obtain ⟨st, b, I, hst⟩ := aux_lem_182 P P⁻¹ (Matrix.mul_nonsing_inv P h_step_28935) (Matrix.nonsing_inv_mul P h_step_28935)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, aux_sym_5787 𝔩 τ → ∀ x ∈ aux_sym_4713 𝔩, st x ∈ aux_sym_4713 𝔩 := by
    intro 𝔩 h_step_13154 x hx
    have aux_sym_2720 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (aux_lem_9645 h_step_13154.2.1 x hx)
    have e : aux_sym_9137 τ * st x = aux_sym_9137 τ * (aux_sym_822 τ * x * aux_sym_822 τ) := by
      rw [hst, aux_sym_9137, Matrix.mul_neg, ← Matrix.mul_assoc, aux_sym_2720, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (aux_sym_822 τ) x, Matrix.mul_assoc _ (aux_sym_822 τ), ← Matrix.mul_assoc (aux_sym_822 τ) (aux_sym_822 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_step_13154).1 x hx
  obtain ⟨-, -, -, aux_sym_6589, -, hpr⟩ := h5 g 𝔥 τ h_step_39911
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_step_39449⟩ := h5 g 𝔫 τ h_step_32601
  obtain ⟨v, aux_sym_6589⟩ := (aux_sym_6589 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, aux_sym_7858, -⟩ := hpr N v aux_sym_6589
  obtain ⟨p1, p2, aux_sym_838, -⟩ := h_step_39449 N₀ v₀ hv₀
  have he : aux_sym_7730 (aux_sym_4713 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, aux_sym_7858⟩
  have hp₀ : aux_sym_7730 (aux_sym_4713 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, aux_sym_838⟩
  have aux_sym_6804 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : aux_sym_7730 (aux_sym_4713 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [aux_eq_lem_1749]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [aux_eq_lem_1749, hp₀.id x hx, smul_smul, inv_mul_cancel₀ aux_sym_6804]
    · rw [aux_eq_lem_1749, aux_eq_lem_1749, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_step_19628, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_step_39911) (hstab 𝔫 h_step_32601)
    (le_of_submodule_lem_44 _ fun A hA => aux_sym_7332 (hle hA)) (aux_mem_lem_1350 aux_sym_8526) (trace_eq_zero_of_submodule_lem h_step_31583)
  refine ⟨D, h_step_19628.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, aux_sym_4104⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [aux_eq_lem_8692]), fun Y hY => ?_⟩
  have h := aux_sym_4104 _ (aux_sym_7332 hY)
  rw [← aux_eq_lem_8692, ← aux_eq_lem_8692, ← Rat.cast_natCast, ← aux_eq_lem_5416, ← aux_eq_lem_7875, ← aux_eq_lem_4133, trace_eq_lem_32] at h
  exact_mod_cast h

end aux_sym_9078
