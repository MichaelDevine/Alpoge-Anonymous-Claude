module

public import Proofs.Integration.IntegralPrimeExp

@[expose] public section

namespace aux_sym_10207

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def primeLogFinsetDef_7 (sh : G → ℕ → ℝ) (σ : G) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    Real.log pj.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1
  else 0

end aux_sym_10207
