import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.NumberField.NumberFieldMvpolyMatrix15

namespace aux_sym_3715.AuxNs3923

open AuxNs372 Matrix Complex Filter Topology Polynomial
open aux_sym_4191 (complexDef_566)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure AuxNs79 (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  aux_sym_1139 : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, complexDef_566 (f z) (f w) ↔ π z = π w
  aux_sym_8220 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  aux_sym_1588 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def auxDef_13567 (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end aux_sym_3715.AuxNs3923
