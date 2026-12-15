module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart15
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1216.PolynomialRingsNs1710

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_eq_lem_390 (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.IsAbelianHeightsEqZeroPred8 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.IsAbelianHeightsEqZeroPred8 b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ (hP.smul (inv_ne_zero h0)) i

theorem core_arithmetic_eq_lem_24068 (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.IsAbelianHeightsEqZeroPred8 o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.value_2 a b (fun j => ξ j / ξ b) D = ω.value_2 a o ξ D := by
  rw [sum_mem_lem_1618 hρ hξ h0 a D]
  simp [PolynomialRingsNs1216.value_2, hb]

end PolynomialRingsNs1216.PolynomialRingsNs1710

open PolynomialRingsNs1216.PolynomialRingsNs1710 in
theorem PolynomialRingsNs1216.PolynomialRingsNs1710 (h_step_hyp_12104 : MvpolyPolyStruct92) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508)
    (mvpoly_poly_submodule_exists_lem_6 : ω.IsMvpolyPolySumExistsPred) (polynomial_rings_eq_lem_148 : ω.Closed2) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.IsMvpolyPolyEqZeroPred o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.injDef f).IsAbelianHeightsEqZeroPred8 o ξ) : (ω.injDef f).IsMvpolyPolyPropPred22 o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have h_le_hyp_10960 : Homogeneous2 fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.injDef f).IsAbelianHeightsEqZeroPred8 b x := polynomial_rings_eq_lem_390 h_le_hyp_10960 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := h_step_hyp_12104 k r ι ρ hρ ω G mvpoly_poly_submodule_exists_lem_6 polynomial_rings_eq_lem_148 K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.IsAbelianHeightsEqZeroPred8 b x := (PolynomialRingsNs1216.polynomial_rings_iff_lem_100 f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have core_arithmetic_eq_lem_15176 : ω.value_2 a b x (D.restrictScalars k) = (ω.injDef f).value_2 a o ξ D := by
      rw [← core_arithmetic_eq_lem_24068 h_le_hyp_10960 _ hξ (hΛ b) h0 a D, PolynomialRingsNs1216.polynomial_rings_eq_lem_5362 f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [core_arithmetic_eq_lem_15176, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_124 f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end Corollaries.LogCotangent
