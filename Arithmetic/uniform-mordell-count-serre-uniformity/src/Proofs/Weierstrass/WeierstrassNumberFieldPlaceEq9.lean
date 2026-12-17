module

public import Proofs.Weierstrass.WeierstrassNumberFieldPlace6

@[expose] public section

namespace AuxNs3019

open NumberField WeierstrassCurve

open Classical in
theorem weierstrass_complex_eq_of_number_field_lem {L : Type} [Field L] [NumberField L] (hU : weierstrassComplexDef_31)
    (hA : weierstrassComplexDef_6) (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) (v : InfinitePlace L) (p : ℕ)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hpP : p • P = 0) :
    ∃ (Lp : PeriodPair) (z : ℂ), weierstrassComplexDef_10 (W.map v.embedding) Lp ∧ z ∉ Lp.lattice ∧
      (p : ℂ) * z ∈ Lp.lattice ∧ v.embedding (P.xRep 0 + W.b₂ / 12) = Lp.weierstrassP z := by
  let _ : Algebra L ℂ := v.embedding.toAlgebra
  have h_step_49070 : (W.map v.embedding).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  obtain ⟨Lp, hLp⟩ := hU _ h_step_49070
  obtain ⟨φ, h_step_22458, h_step_8811, h_step_46656⟩ := hA _ Lp hLp
  let ι : W.toAffine.Point →+ (W.map v.embedding).toAffine.Point :=
    Affine.Point.map (W' := W) (Algebra.ofId L ℂ)
  have hι : Function.Injective ι := Affine.Point.map_injective (W' := W) (Algebra.ofId L ℂ)
  obtain ⟨z, hz⟩ := h_step_22458 (ι P)
  have h_step_18726 : z ∉ Lp.lattice := by
    intro h
    apply hP
    apply hι
    rw [map_zero, ← hz]
    exact (h_step_8811 z).mpr h
  refine ⟨Lp, z, hLp, h_step_18726, ?_, ?_⟩
  · apply (h_step_8811 _).mp
    rw [← nsmul_eq_mul, map_nsmul, hz, ← map_nsmul, hpP, map_zero]
  · have hx := h_step_46656 z h_step_18726
    rw [hz] at hx
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP
    · have h_step_26963 : (ι (Affine.Point.some x y h)).xRep 0 = v.embedding x := rfl
      rw [h_step_26963, WeierstrassCurve.map_b₂] at hx
      rw [map_add, map_div₀, map_ofNat]
      change v.embedding x + _ = _
      rw [hx]
      ring

end AuxNs3019
