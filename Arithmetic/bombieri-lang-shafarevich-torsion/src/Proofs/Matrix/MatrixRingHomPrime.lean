import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe

open AuxNs1944 AuxNs372 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K F M M' : AuxStruct297} {A : AuxNs4256 K} {B : AuxNs4256 F} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev aux_sym_3836 (A : SchemeGaloisNs.AuxNs4256 K) : AuxNs4256 K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : SchemeGaloisNs.AuxNs4256 K} {l r : ℕ} [Fact l.Prime]
end aux_sym_4240.aux_sym_7528

end
