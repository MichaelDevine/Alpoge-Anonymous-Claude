module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial Module
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field
open Fintype (card)

namespace IntermediateFieldMvpolyNs18

variable {ι K : Type} [Field K] [CharZero K]

def aux_decl_105 (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem alg_hom_eq_lem_168 (w : ι → K) : algebraMap (gen w) K ∘ aux_decl_105 w = w := rfl

theorem aux_eq_lem_15195 (w : ι → K) : gen (aux_decl_105 w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem intermediate_field_lem [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (aux_decl_105 w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact aux_eq_lem_15195 w

omit [CharZero K] in
theorem aeval_of_mvpoly_lem_11 {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end IntermediateFieldMvpolyNs18

open IntermediateFieldMvpolyNs18 in
theorem aux_lem_32366 : intermediateFieldDerivationMvpolyDef := by
  intro hTU h_step_39657 σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := aux_decl_105 x'
  have hcomp : ι ∘ x₀ = x' := alg_hom_eq_lem_168 x'
  have aux_sym_398 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [aeval_of_mvpoly_lem_11, hcomp]
  have aux_sym_6647 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [aux_sym_398, hzero', map_zero])
  have aux_sym_6395 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [aux_sym_398]
  have h_step_47101 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := h_step_39657 σ ν (gen x') ρ x₀ (aux_eq_lem_15195 x') aux_sym_6647 aux_sym_6395 h_step_47101
  have aux_sym_6589 : (fun s l => ι (aux_sym_1508 s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := aux_sym_2511
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, aux_sym_398]
  refine ⟨gen x', inferInstance, inferInstance, ι, aux_sym_1508.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, intermediate_field_lem x', hcomp, fun I => ?_⟩
  rw [aux_sym_7846, RingHom.map_det, matrixDetDef_2, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← aux_sym_6589]
  rfl

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
