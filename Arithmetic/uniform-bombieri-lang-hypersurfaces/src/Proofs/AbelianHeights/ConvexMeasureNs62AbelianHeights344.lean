module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticExists
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.CoreArithmetic.CorollariesCoreArithmetic3240

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem abelian_heights_prop_lem_344 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem zmod_eq_of_matrix_inj_lem {G : Type} [AddCommGroup G] {p : ℕ}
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

private theorem abelian_heights_eq_zero_of_matrix_det_lem {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem matrix_prop_of_prime_lem_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : IsAbelianHeightsExistsPred46 W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (core_arithmetic_eq_lem_7230 : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → absZmodDef_24 k p v τ = absDef_238 k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), MatrixLinearNs2686 J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ CoreArithmeticNs1500 σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, h_step_hyp_33584⟩, ⟨matrix_linear_mem_lem_1702, diff_det_eq_of_matrix_lem_6⟩, h_step_hyp_63322⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : SchemesCurvesStruct92 W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have h_step_hyp_52698 : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := abelian_heights_prop_lem_344 W f
  obtain ⟨P, h_det_hyp_38, hP⟩ := matrix_det_ne_zero_of_prime_inj_lem p (φ.comp e₀) e (hφ.comp he₀) he core_arithmetic_eq_lem_7230
  have h_val_hyp_196 : IsUnit P.det := isUnit_iff_ne_zero.mpr h_det_hyp_38
  have h_eq_hyp_6392 : IsUnit P := P.isUnit_iff_isUnit_det.mpr h_val_hyp_196
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ h_val_hyp_196]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P h_val_hyp_196, Matrix.one_mul, Matrix.trace_transpose, matrix_linear_mem_lem_1702]
  · rw [Matrix.det_conj h_eq_hyp_6392, Matrix.det_transpose]
    exact diff_det_eq_of_matrix_lem_6
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_6998 σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (schemesCurvesDef_452 W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    matrix_det_ne_zero_of_prime_inj_lem p ((schemesCurvesDef_452 W g).comp e₀) e₀ (hgi.comp he₀) he₀ h_step_hyp_33584
  obtain ⟨s, hs⟩ := h_step_hyp_63322 g
  have h_matrix_hyp_10 := zmod_eq_of_matrix_inj_lem e₀ he₀ (schemesCurvesDef_452 W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj h_eq_hyp_6392]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P h_val_hyp_196, Matrix.one_mulVec]⟩
    have h_eq_hyp_9568 : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ h_val_hyp_196, Matrix.mulVec_mulVec]
    rw [h_eq_hyp_9568]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, matrix_zmod_eq_zero_lem_14, map_zero]
    have core_arithmetic_eq_lem_15176 : P *ᵥ w ≠ 0 := fun h => hw (abelian_heights_eq_zero_of_matrix_det_lem h_det_hyp_38 h)
    have h_step_hyp_14728 : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (abelian_heights_eq_zero_of_matrix_det_lem hMdet (abelian_heights_eq_zero_of_matrix_det_lem h_det_hyp_38 h))
    rw [hτ k _ core_arithmetic_eq_lem_15176, hτ k _ h_step_hyp_14728, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h_step_hyp_52698,
      h_step_hyp_52698]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (abelian_heights_prop_lem_344 W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (abelian_heights_eq_lem_694 (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have core_arithmetic_eq_lem_23628 : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, core_arithmetic_eq_lem_23628, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, h_matrix_hyp_10, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, h_matrix_hyp_10, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end Corollaries.ConvexMeasureNs62
