import Mathlib

namespace ProjectiveVarieties.AbelianHeightsNs450

theorem matrix_det_ne_zero_of_sum_lem_10 {ι α k : Type} [Fintype ι] [DecidableEq ι] [Field k] (v : α → ι → k)
    (h : ∀ y : ι → k, (∀ a, ∑ r, v a r * y r = 0) → y = 0) :
    ∃ I : ι → α, (Matrix.of fun q r => v (I q) r).det ≠ 0 := by
  have ht : Submodule.span k (Set.range v) = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 coeff_ne_zero_of_val_lem)
    have h1 := h (fun r => f fun j => if r = j then 1 else 0) fun a => by
      have h2 := hle (Submodule.subset_span ⟨a, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h2
      exact h2
    refine hf (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun r _ => by rw [show f _ = 0 from congrFun h1 r, smul_zero]
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' k v
  let b := Module.Basis.mk hl (by rw [hs, ht])
  let e := (Pi.basisFun k ι).indexEquiv b
  refine ⟨a ∘ e, ?_⟩
  have h1 : LinearIndependent k (Matrix.of fun q r => v (a (e q)) r).row := hl.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h1)).ne_zero

end ProjectiveVarieties.AbelianHeightsNs450
