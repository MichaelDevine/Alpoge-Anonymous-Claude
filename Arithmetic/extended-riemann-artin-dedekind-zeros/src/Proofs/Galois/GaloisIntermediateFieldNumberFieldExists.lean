module

public import Proofs.Galois.GaloisNumberFieldAlgHom20

@[expose] public section

namespace aux_sym_10207.AuxNs1394

open NumberField IntermediateField

theorem aux_lem_2917 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower K L M) (_ : IsGalois ℚ M), IsGalois K M := by
  let A := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ L A
  haveI : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ L A
  haveI hfin : FiniteDimensional ℚ M := inferInstance
  haveI hnorm : Normal ℚ M := inferInstance
  haveI h_step_43967 : IsGalois ℚ M := ⟨⟩
  letI aux_sym_971 : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI tow : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI aux_sym_6672 : NumberField M := ⟨⟩
  refine ⟨M, inferInstance, aux_sym_6672, aux_sym_971, inferInstance, tow, ?_, ?_⟩
  · convert h_step_43967
  · exact IsGalois.tower_top_of_isGalois ℚ K M

end aux_sym_10207.AuxNs1394
