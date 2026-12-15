import Proofs.ComplexAnalytic.ZComplexAnalyticLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Z.MatrixLinearNs466
open Matrix MvPolynomial Filter Topology PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers linear_recurrence_le_lem)
open OptimalSubvarieties (ArtinGaloisNs3122)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
theorem artin_galois_eq_lem_7014 : Countable AlgebraicNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
theorem artin_galois_prop_lem_86 {s : Set ℂ} {F : Subfield ℂ} (hs : s ⊆ F) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ s) t) : IsAlgebraic F t := by
  have q : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ F := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
  have le : Algebra.adjoin ℚ s ≤ (F.toIntermediateField q).toSubalgebra := Algebra.adjoin_le hs
  exact h.ringHom_of_comp_eq ((algebraMap (Algebra.adjoin ℚ s) ℂ).codRestrict F fun a => le a.2) (RingHom.id ℂ)
    (fun a b e => Subtype.ext (congrArg (fun x : F => (x : ℂ)) e)) (RingHom.ext fun _ => rfl)

end PureShimura.Z.MatrixLinearNs466
