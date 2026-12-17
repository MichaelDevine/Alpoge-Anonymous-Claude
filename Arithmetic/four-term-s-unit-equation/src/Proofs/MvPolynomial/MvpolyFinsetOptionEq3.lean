module
public import Proofs.Derivation.DerivationMvpolyMatrixMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial

namespace AuxNs2955

variable {ι : Type} [DecidableEq ι]

theorem eq_of_finset_lem_323 (T : Finset ι) (a : ℤ) : mvpolyFinsetOptionDef_3 T (C a) = C (C a) := by
  simp [mvpolyFinsetOptionDef_3]

theorem eq_of_mvpoly_finset_lem_7 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvpolyFinsetOptionDef_3 T (p + q) = mvpolyFinsetOptionDef_3 T p + mvpolyFinsetOptionDef_3 T q := by
  simp [mvpolyFinsetOptionDef_3]

theorem eq_of_mvpoly_finset_lem_10 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvpolyFinsetOptionDef_3 T (p * q) = mvpolyFinsetOptionDef_3 T p * mvpolyFinsetOptionDef_3 T q := by
  simp [mvpolyFinsetOptionDef_3]

end AuxNs2955

open AuxNs2955 in
theorem aux_lem_9789 : AuxNs2955 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [eq_of_finset_lem_323]; simp
  | add p q hp hq => simp only [eq_of_mvpoly_finset_lem_7, map_add, hp, hq]
  | mul_X p n hp =>
    rw [eq_of_mvpoly_finset_lem_10, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [mvpolyFinsetOptionDef_3, finsetOptionDef_12]
    · by_cases hi : i ∈ T
      · simp [mvpolyFinsetOptionDef_3, finsetOptionDef_12, hi]
      · simp [mvpolyFinsetOptionDef_3, finsetOptionDef_12, hi]

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
