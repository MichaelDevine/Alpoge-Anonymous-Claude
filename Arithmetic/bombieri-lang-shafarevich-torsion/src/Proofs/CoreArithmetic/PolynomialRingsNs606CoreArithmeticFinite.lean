import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.CoreArithmetic.SchemesCurvesNs36SurjNeZero

namespace SchemesCurvesNs36.PolynomialRingsNs606

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10}

theorem core_arithmetic_finite_lem_4 (h : IsSurjNeZeroPred) (X : SchemesCurvesNs602 K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := CoreArithmeticNs1034 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem core_arithmetic_mem_lem_1274 {X : SchemesCurvesNs602 K} {s : Set (CoreArithmeticNs1034 X)} (hs : s.Finite) :
    ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : CoreArithmeticNs1034 X => abs_exists_of_matrix_lem_2 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end SchemesCurvesNs36.PolynomialRingsNs606
