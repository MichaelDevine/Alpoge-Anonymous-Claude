import Proofs.General.AuxModule4
import Proofs.Scheme.SchemeNumberFieldAlgHom
import Proofs.MvPolynomial.MvpolyPolyRingHom37
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalizationNonempty
import Proofs.MvPolynomial.MvpolyRingHomComplexEq3
import Proofs.NumberField.NumberFieldRingHomComplex
import Proofs.Matrix.MatrixFilter
import Proofs.Scheme.SchemeRingHomAlgHomEq2
import Proofs.Scheme.SchemeMatrixSubmoduleEq
import Mathlib

namespace aux_sym_3715.B.G

open Filter Topology Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def aux_sym_3604 (F : E → ℂ) : Prop := ∀ a, ∃ p q : E → ℂ, AnalyticAt ℂ p a ∧ AnalyticAt ℂ q a ∧
  (∃ᶠ z in 𝓝 a, q z ≠ 0) ∧ ∀ᶠ z in 𝓝 a, q z ≠ 0 → p z = q z * F z

end aux_sym_3715.B.G
