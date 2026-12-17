module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.NumberField.NumberFieldMatrixDetEq13
import Proofs.General.AuxLemmas1051
import Proofs.NumberField.NumberFieldRingHomAlgHom11

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem of_weierstrass_lem_34 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem zmod_eq_of_matrix_lem_10 {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem eq_zero_of_matrix_det_lem {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem matrix_det_ne_zero_of_weierstrass_lem_5 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : weierstrassDef_14 W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (aux_sym_3246 : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → zmodComplexDef_17 k p v τ = auxDef_5486 k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs6298 J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ aux_sym_3792 σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, h_step_29572⟩, ⟨aux_sym_6778, aux_sym_6395⟩, h_step_56076⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : auxDef_4766 W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have h_step_46656 : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := of_weierstrass_lem_34 W f
  obtain ⟨P, h_step_18576, hP⟩ := matrix_det_ne_zero_of_prime_lem p (φ.comp e₀) e (hφ.comp he₀) he aux_sym_3246
  have h_step_32599 : IsUnit P.det := isUnit_iff_ne_zero.mpr h_step_18576
  have h_step_36880 : IsUnit P := P.isUnit_iff_isUnit_det.mpr h_step_32599
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ h_step_32599]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P h_step_32599, Matrix.one_mul, Matrix.trace_transpose, aux_sym_6778]
  · rw [Matrix.det_conj h_step_36880, Matrix.det_transpose]
    exact aux_sym_6395
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := alg_hom_eq_of_number_field_ring_hom_lem σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (aux_sym_5431 W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    matrix_det_ne_zero_of_prime_lem p ((aux_sym_5431 W g).comp e₀) e₀ (hgi.comp he₀) he₀ h_step_29572
  obtain ⟨s, hs⟩ := h_step_56076 g
  have h_step_19980 := zmod_eq_of_matrix_lem_10 e₀ he₀ (aux_sym_5431 W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj h_step_36880]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P h_step_32599, Matrix.one_mulVec]⟩
    have h_step_54617 : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ h_step_32599, Matrix.mulVec_mulVec]
    rw [h_step_54617]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, aux_eq_zero_lem_2038, map_zero]
    have aux_sym_6589 : P *ᵥ w ≠ 0 := fun h => hw (eq_zero_of_matrix_det_lem h_step_18576 h)
    have h_step_12978 : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (eq_zero_of_matrix_det_lem hMdet (eq_zero_of_matrix_det_lem h_step_18576 h))
    rw [hτ k _ aux_sym_6589, hτ k _ h_step_12978, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h_step_46656,
      h_step_46656]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (of_weierstrass_lem_34 W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (eq_of_ring_hom_lem_110 (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have aux_sym_10106 : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, aux_sym_10106, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, h_step_19980, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, h_step_19980, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end AuxNs3019.AuxNs273
