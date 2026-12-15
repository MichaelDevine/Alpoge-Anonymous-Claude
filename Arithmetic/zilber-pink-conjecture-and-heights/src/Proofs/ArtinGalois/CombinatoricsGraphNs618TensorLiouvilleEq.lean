module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ExpLe472

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem ArtinGaloisNs2986.tensor_liouville_eq_of_matrix_lem {sc : CoreArithmeticNs3364} (hω : w.ArtinGaloisNs846 sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, ConvexMeasureNs1910 sc.n (a i)) {V : ν → towerBound → 𝓞 L} {x : w.W.M.F} (h : w.ArtinGaloisNs2986 sc a V x) :
    w.ArtinGaloisNs2986 sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ConvexMeasureNs10.ConvexMeasureNs2124.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨h_step_hyp_57612, h_eq_hyp_6414⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun o k => E (e'.symm k) o := MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (by convert h_step_hyp_57612) e'.symm.injective
  have hp' : ∀ α τ', card_abs_prod_le_lem (fun o => E (e'.symm (α, τ')) o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := h_eq_hyp_6414 (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert h_exp_le_hyp_114, hp'⟩
  have hb := AnalyticZeroFree.ArtinGaloisNs2490.core_arithmetic_eq_of_prime_zmod_lem_10 w.combinatoricsGraphDef_32 P sc.n e' hs h_exp_le_hyp_114
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (core_arithmetic_prop_lem_1546 Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (e.symm i.1, i.2)) (E i)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => w.combinatoricsGraphDef_32.cone_2 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.zmodZmodDef P x)) hb').le.trans hd

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
