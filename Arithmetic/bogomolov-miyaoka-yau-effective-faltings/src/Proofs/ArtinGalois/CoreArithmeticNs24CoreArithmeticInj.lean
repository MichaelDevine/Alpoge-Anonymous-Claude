module

public import Proofs.ArtinGalois.CoreArithmeticNs24MvpolyPolyStruct188

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open MvPolynomial Module
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

namespace ArtinGaloisNs918

variable {ι K : Type} [Field K] [CharZero K]

def core_arithmetic_prop_of_inj_lem (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem artin_galois_eq_lem_4504 (w : ι → K) : algebraMap (gen w) K ∘ core_arithmetic_prop_of_inj_lem w = w := rfl

theorem artin_galois_eq_lem_9660 (w : ι → K) : gen (core_arithmetic_prop_of_inj_lem w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem inf_place_fin_place_eq_zero_lem [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (core_arithmetic_prop_of_inj_lem w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact artin_galois_eq_lem_9660 w

omit [CharZero K] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end ArtinGaloisNs918

open ArtinGaloisNs918 in
theorem artin_galois_eq_lem_10240 : IsMvpolyPolyExistsPred50 := by
  intro hTU h_step_hyp_44922 σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := core_arithmetic_prop_of_inj_lem x'
  have hcomp : ι ∘ x₀ = x' := artin_galois_eq_lem_4504 x'
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, hcomp]
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hzero', map_zero])
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have h_step_hyp_53206 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := h_step_hyp_44922 σ ν (gen x') ρ x₀ (artin_galois_eq_lem_9660 x') witt_subspace_eq_zero_lem_174 diff_det_eq_of_matrix_lem_6 h_step_hyp_53206
  have core_arithmetic_eq_lem_15176 : (fun s l => ι (deriv_sum_eq_of_coeff_lem s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := diff_deriv_eq_lem_12
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12]
  refine ⟨gen x', inferInstance, inferInstance, ι, deriv_sum_eq_of_coeff_lem.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, inf_place_fin_place_eq_zero_lem x', hcomp, fun I => ?_⟩
  rw [abelianHeightsDef_608, RingHom.map_det, matrixDetDef_4, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← core_arithmetic_eq_lem_15176]
  rfl

end Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
