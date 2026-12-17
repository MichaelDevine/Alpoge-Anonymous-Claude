import Proofs.NumberField.NumberFieldMvpolyFinrank29

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4403

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem le_of_finset_lem_86 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : aux_sym_5845 T l ≤ aux_sym_5845 T' l := by
  unfold aux_sym_5845
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem aux_le_lem_2374 {dep : ι → ℕ} {y : aux_sym_3628 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    submoduleComapDef dep K y ω θ ≤ submoduleComapDef dep K y ω' θ :=
  fun _ hQ => aux_iff_lem_549.2 fun a ha => lt_of_lt_of_le (aux_iff_lem_549.1 hQ a ha) (aux_lem_31732 h a)

theorem eq_of_finset_coeff_lem [Fintype ι] {dep : ι → ℕ} {y y' : aux_sym_3628 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    submoduleComapDef dep K y (aux_sym_5845 T) θ = submoduleComapDef dep K y' (aux_sym_5845 T) θ := by
  refine eq_of_witt_lem_23 fun l hl => AuxNs5079.witt_coeff_iff_lem_4.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [aux_sym_5845, h'])

end AuxNs4403

open AuxNs4403 in
theorem aux_lem_24982 : AuxNs4403 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [eq_of_finset_coeff_lem h]
  exact aux_le_lem_2374 (le_of_finset_lem_86 hT)

end aux_sym_5167.aux_sym_10058.AuxStruct12
