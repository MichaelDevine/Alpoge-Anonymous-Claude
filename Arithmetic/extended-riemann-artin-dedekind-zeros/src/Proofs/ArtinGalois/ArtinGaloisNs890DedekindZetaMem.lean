module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrimePart4
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2486IdealNormIdeal
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs890

open NumberField

open scoped Classical in
theorem dedekind_zeta_mem_of_galois_lem {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (repSumDef (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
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
  have h_eq_hyp_9734 : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have diff_on_diff_exists_lem_8 : repSumDef (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      repSumDef (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [h_eq_hyp_9734]
    unfold repSumDef
    congr 1
    funext vj
    unfold idealNormIdealPrimeSpectrumDef
    rw [CoreArithmeticNs70.artin_galois_prop_of_prime_spectrum_galois_lem_10 (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [diff_on_diff_exists_lem_8, ArtinGaloisNs2486.artin_galois_prop_of_galois_lem_40 hs,
    CoreArithmeticNs70.dedekind_zeta_eq_of_galois_lem (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs890
