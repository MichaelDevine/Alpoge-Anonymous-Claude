module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs616
open AlgebraicGeometry Arithmetic2.V.SchemeSetting

variable {k : Type} [Field k] {V : SchemesCurvesNs610 k}

private theorem schemes_curves_prop_lem_1516 {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.IsIdealSumExistsPred x ω) : SchemesCurvesPointsNs.IsIdealSumExistsPred (V := wittSubspaceDef_994 V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem schemes_curves_eq_lem_2872 {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end Arithmetic2.CompleteVarieties.SchemesCurvesNs616

namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry Arithmetic2.V.SchemeSetting SchemesCurvesNs616

theorem schemes_curves_eq_lem_328 : SchemesCurvesNs616 := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, h_le_hyp_5316, hreg⟩ := hω x
  have hu := hD U h x hxU h_le_hyp_5316
  have core_arithmetic_eq_lem_15176 := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have h_step_hyp_32982 : PolynomialRingsNs314 x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := schemes_curves_prop_lem_1516 hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h0 => core_arithmetic_eq_lem_15176.1 (by rw [h0, zero_div])
  rw [schemes_curves_eq_lem_2872 a hg0 matrix_linear_exists_lem_1318]
  exact (localRing x).mul_mem ((localRing x).mul_mem h_step_hyp_32982 hu.2.2) ((localRing x).pow_mem core_arithmetic_eq_lem_15176.2.2 a)

end Arithmetic2.CompleteVarieties
