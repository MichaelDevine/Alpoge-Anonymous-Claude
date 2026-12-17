import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Scheme.SchemeNumberFieldRingHomEq

namespace aux_sym_4240.aux_sym_4831

open AuxNs1944 AuxNs372 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits AuxNs3187 AuxNs774 TensorProduct aux_sym_5868
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem finset_eq_lem_59 (P : AuxNs372.AuxStruct92 A) : ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact aux_lem_8912 P

end aux_sym_4240.aux_sym_4831
