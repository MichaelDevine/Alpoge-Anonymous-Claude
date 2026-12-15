module
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEq
public import Proofs.CoreArithmetic.MatrixLinearNs2620ArtinGaloisNe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TensorProduct
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}

namespace MatrixLinearNs2620

theorem mvpoly_poly_eq_lem_324 {E A L n : Type} [Field E] [CommRing A] [CommRing L] [Algebra E A] [Algebra E L]
    (ξ : n → A) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    ∃ φ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range →ₐ[E] L,
      ∀ l, φ ⟨ξ l, X l, aeval_X ξ l⟩ = x l := by
  let f := (aeval ξ : MvPolynomial n E →ₐ[E] A).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have det_exists_lem_30 : ∀ q ∈ RingHom.ker f, (aeval x : MvPolynomial n E →ₐ[E] L) q = 0 := fun q hq =>
    h q (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hq))
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval x) det_exists_lem_30).comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom,
    fun l => ?_⟩
  have e : (⟨ξ l, X l, aeval_X ξ l⟩ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range) = f (X l) :=
    Subtype.ext (by simp [f])
  have e2 : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f (X l)) = Ideal.Quotient.mk _ (X l) := by
    rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [AlgHom.comp_apply, e]
  erw [e2]
  rw [Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem InjStruct32 (k E K K' : Type) [Field k] [Field E] [IsAlgClosed E] [Field K] [Field K']
    [Algebra k E] [Algebra E K] [Algebra E K'] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂), Function.Injective (Algebra.TensorProduct.productMap i i') := by
  haveI := artin_galois_prop_lem_2064 (E := E) (A := K) (B := K')
  letI : Algebra k (FractionRing (K ⊗[E] K')) :=
    ((algebraMap E (FractionRing (K ⊗[E] K'))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K ⊗[E] K'), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K'),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K'), ?_⟩
  have : Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K'))).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K')) ((IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K')) =
      IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K')) := by
    apply Algebra.TensorProduct.ext' fun a b => ?_
    simp [← map_mul]
  rw [this]
  exact IsFractionRing.injective _ _

end MatrixLinearNs2620

namespace PolynomialRingsNs1216.PolynomialRingsNs1508
variable {E K K' K₂ L : Type} [Field E] [Field K] [Field K'] [Field K₂] [Field L] [Algebra k E] [Algebra k K]
  [Algebra k K'] [Algebra k K₂] [Algebra k L] [Algebra E K] [Algebra E K'] [Algebra E K₂] [Algebra E L]
  [IsScalarTower k E K] [IsScalarTower k E K'] [IsScalarTower k E K₂] [IsScalarTower k E L]

theorem polynomial_rings_prop_of_inj_lem_60 (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ) (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : G.CoreArithmeticNs62 K} {P' : G.CoreArithmeticNs62 K'}
    {p p' : G.CoreArithmeticNs62 L} (hp : P.Specialises E p) (hp' : P'.Specialises E p') :
    (G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) P').Specialises E (p - p') := by
  obtain ⟨b, ξ, x, h_step_hyp_44974, hpx, -, -, hs⟩ := hp.convex_measure_exists_lem_112 hρ
  obtain ⟨b', val_fld_48, x', h_step_hyp_61466, h_step_hyp_2054, -, -, hs'⟩ := hp'.convex_measure_exists_lem_112 hρ
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := E) ξ x hs
  obtain ⟨φ', hφ'⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := E) val_fld_48 x' hs'
  let A := (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K).range
  let A' := (aeval val_fld_48 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K').range
  let iR : A ⊗[E] A' →ₐ[E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_le_hyp_14212 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
      Subtype.val_injective Subtype.val_injective)
  let h_step_hyp_50160 : A ⊗[E] A' →ₐ[E] L := Algebra.TensorProduct.productMap φ φ'
  let z : Fin (r + 1) → A ⊗[E] A' := fun l => (⟨ξ l, X l, aeval_X ξ l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (r + 1) → A ⊗[E] A' := fun l => (1 : A) ⊗ₜ (⟨val_fld_48 l, X l, aeval_X val_fld_48 l⟩ : A')
  have e1 : (fun l => iR.restrictScalars k (z l)) = fun l => i.restrictScalars k (ξ l) := by
    funext l; simp [iR, z]
  have e2 : (fun l => iR.restrictScalars k (z' l)) = fun l => i'.restrictScalars k (val_fld_48 l) := by
    funext l; simp [iR, z']
  have matrix_linear_eq_lem_9940 : (fun l => h_step_hyp_50160.restrictScalars k (z l)) = x := by funext l; simp [h_step_hyp_50160, z, hφ]
  have matrix_linear_eq_lem_662 : (fun l => h_step_hyp_50160.restrictScalars k (z' l)) = x' := by funext l; simp [h_step_hyp_50160, z', hφ']
  have hQ := G.polynomial_rings_eq_lem_3870 hρ (i.restrictScalars k) h_step_hyp_44974
  have hQ' := G.polynomial_rings_eq_lem_3870 hρ (i'.restrictScalars k) h_step_hyp_61466
  rw [← e1] at hQ
  rw [← e2] at hQ'
  rw [← matrix_linear_eq_lem_9940] at hpx
  rw [← matrix_linear_eq_lem_662] at h_step_hyp_2054
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := G.polynomial_rings_eq_of_inj_lem_20 (iR.restrictScalars k) h_le_hyp_14212 (h_step_hyp_50160.restrictScalars k) z z' hQ hQ' hpx h_step_hyp_2054
  exact CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 iR h_le_hyp_14212 h_step_hyp_50160 w hw1 core_arithmetic_exists_lem_718

end PolynomialRingsNs1216.PolynomialRingsNs1508
end Corollaries.LogCotangent
