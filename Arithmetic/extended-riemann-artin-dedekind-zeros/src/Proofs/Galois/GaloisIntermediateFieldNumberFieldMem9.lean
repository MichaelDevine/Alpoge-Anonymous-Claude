module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Galois.GaloisNumberFieldAlgHomEq8
public import Proofs.Galois.GaloisIntermediateFieldNumberField45
public import Proofs.Galois.GaloisNumberFieldFinrankLe4
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace aux_sym_10207.AuxNs6470.GaloisIntermediateFieldNs6

open NumberField

open scoped Classical in
theorem intermediate_field_complex_mem_of_galois_lem {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (complexSumDef_24 (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
      dedekindZeta (IntermediateField.fixedField H) s := by
  have hmem : ∀ g : Gal(M/F),
      g ∈ H ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g = 1 := by
    intro g
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField]
  have hidx : (H.index : ℂ) = (Module.finrank F (IntermediateField.fixedField H) : ℂ) := by
    have h1 : H.index = Nat.card Gal(IntermediateField.fixedField H/F) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank]
  have h_step_55675 : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have aux_sym_5417 : complexSumDef_24 (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      complexSumDef_24 (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [h_step_55675]
    unfold complexSumDef_24
    congr 1
    funext vj
    unfold idealComplexDef_6
    rw [AuxNs135.alg_hom_eq_of_galois_number_field_lem_2 (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [aux_sym_5417, GaloisNumberFieldNs101.finrank_complex_eq_of_galois_lem hs,
    AuxNs135.complex_exp_eq_of_galois_lem (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end aux_sym_10207.AuxNs6470.GaloisIntermediateFieldNs6
