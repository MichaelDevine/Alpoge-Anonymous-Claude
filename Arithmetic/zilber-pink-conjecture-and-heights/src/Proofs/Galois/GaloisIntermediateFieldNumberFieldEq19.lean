module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace aux_sym_9833

open NumberField

theorem number_field_ideal_eq_of_ring_hom_lem {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃+* K') (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (RingOfIntegers.mapRingEquiv e)) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I _ (RingOfIntegers.mapRingEquiv e) rfl).toEquiv).symm

noncomputable def numberFieldIdealRingHomDef_4 {K K' : Type*} [Field K] [NumberField K] [Field K']
    [NumberField K'] (e : K ≃+* K') : Ideal (𝓞 K) ≃ Ideal (𝓞 K') where
  toFun I := I.map (RingOfIntegers.mapRingEquiv e)
  invFun J := J.map (RingOfIntegers.mapRingEquiv e).symm
  left_inv I := Ideal.map_of_equiv (I := I) (RingOfIntegers.mapRingEquiv e)
  right_inv J := Ideal.map_of_equiv (I := J) (RingOfIntegers.mapRingEquiv e).symm

theorem eq_of_number_field_ring_hom_lem_3 {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K']
    (e : K ≃+* K') : dedekindZeta K = dedekindZeta K' := by
  funext s
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  exact Nat.card_congr ((numberFieldIdealRingHomDef_4 e).subtypeEquiv fun I => by
    rw [show numberFieldIdealRingHomDef_4 e I = I.map (RingOfIntegers.mapRingEquiv e) from rfl,
      number_field_ideal_eq_of_ring_hom_lem])

theorem galois_intermediate_field_of_number_field_lem (K : Type) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (K' : IntermediateField ℚ L), Nonempty (K ≃+* K') := by
  let g : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have : Nonempty (K →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨g⟩
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := { }
  have : IsGalois ℚ L := IsGalois.mk
  let f : K →ₐ[ℚ] L := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure ℚ)).symm g
  exact ⟨L, inferInstance, inferInstance, inferInstance, f.fieldRange,
    ⟨(AlgEquiv.ofInjectiveField f).toRingEquiv⟩⟩

end aux_sym_9833
