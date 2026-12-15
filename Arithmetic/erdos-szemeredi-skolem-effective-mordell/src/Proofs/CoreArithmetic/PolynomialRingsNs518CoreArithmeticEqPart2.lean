module
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankCardStruct8

@[expose] public section

namespace Arithmetic2.PolynomialRingsNs518

theorem core_arithmetic_eq_lem_13090 : ArtinGaloisStruct260 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end Arithmetic2.PolynomialRingsNs518
