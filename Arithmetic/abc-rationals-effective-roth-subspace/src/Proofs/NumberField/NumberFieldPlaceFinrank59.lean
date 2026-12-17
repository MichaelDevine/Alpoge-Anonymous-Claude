import Proofs.Finset.LogFinsetCard26
import Proofs.Finset.ExpEnnrealNnrealEq
import Proofs.Finset.ExpEnnrealNnreal
import Proofs.WittVector.WittMvpolyMatrix65
import Proofs.WittVector.WittMvpolySubmodule87
import Proofs.WittVector.WittRingHomFinsetEq

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open AuxNs2724 _root_.NumberField Module

theorem aux_lem_13762 : auxDef_13441 :=
  aux_lem_8163 (aux_lem_5223 (aux_lem_5405 aux_lem_17734))
      (aux_lem_30117 aux_lem_30148)

theorem exists_hyperplane_of_singleBound_internal (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (h_step_14247 : InfinitePlace K → Fin r → Fin R)
    (aux_sym_5389 : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : AuxNs100 L T h_step_14247 aux_sym_5389) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : lhs L T h_step_14247 aux_sym_5389 x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * aux_decl_372 x))
    (hlt : singleBoundInternal r R (finrank ℚ K) n * (1 + aux_sym_2782 L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < aux_decl_372 x) :
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ aux_decl_372 y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + aux_sym_2782 L) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  obtain ⟨y, hy0, hy, hh⟩ := aux_lem_13762 r R _ n hr K rfl L T h_step_14247 aux_sym_5389 hF x hx
    (by
      rw [Real.rpow_def_of_pos (aux_lem_5927.2.2.1 K r x hx).1]
      refine hle.trans (le_of_eq (congrArg Real.exp ?_))
      rw [aux_decl_372]
      field_simp)
    (by
      rw [aux_sym_260, placeIdealFinsetDef, Real.log_prod fun v _ => Nat.cast_ne_zero.2
        (Ideal.absNorm_eq_zero_iff.not.2 v.maximalIdeal.ne_bot)]
      exact hlt)
  exact ⟨y, hy0, hy, by simpa using hh⟩

end aux_sym_4781.AuxNs4098
