module

public import Proofs.WittSubspace.CorollariesWittSubspace686

@[expose] public section

namespace Corollaries

open NumberField WeierstrassCurve

open Classical in
theorem abelian_heights_exists_of_inf_place_lem {L : Type} [Field L] [NumberField L] (hU : IsAbelianHeightsExistsPred252)
    (hA : IsSurjIffPred2) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), IsAbelianHeightsEqPred336 (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have h_step_hyp_55418 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ h_step_hyp_55418
  obtain ⟨φ, h_surj_hyp_32, h_eq_hyp_1516, h_step_hyp_52698⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := h_surj_hyp_32 (ι P)
  have h_step_hyp_21172 : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (h_eq_hyp_1516 z).mpr h
  refine ⟨Lp, z, hLp, h_step_hyp_21172, ?_, ?_⟩
  · apply (h_eq_hyp_1516 _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := h_step_hyp_52698 z h_step_hyp_21172
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have h_eq_hyp_4654 : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [h_eq_hyp_4654, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end Corollaries
