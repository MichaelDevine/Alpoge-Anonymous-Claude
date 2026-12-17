module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs4374
open AlgebraicGeometry aux_sym_5167.V.aux_sym_956

variable {k : Type} [Field k] {V : AuxNs4306 k}

private theorem aux_lem_30254 {x : V.X} {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (h : V.sumDef_84 x ω) : AuxNs4790.sumDef_84 (V := auxDef_13438 V) x ω := by
  obtain ⟨T, c, z, rfl⟩ := h
  exact ⟨T, fun τ => algebraMap _ V.K (c τ), fun τ i => algebraMap _ V.K (z τ i),
    fun τ => ⟨c τ, rfl⟩, fun τ i => ⟨z τ i, rfl⟩, rfl⟩

private theorem aux_eq_lem_11748 {F : Type} [Field F] {g t f κ d e : F} (n : ℕ) (hg : g ≠ 0)
    (ht : t ≠ 0) : f * (κ * d * e ^ n) = g * t ^ n * f * κ * (g / d)⁻¹ * ((t / e)⁻¹) ^ n := by
  rw [inv_div, inv_div, div_pow]
  field_simp

end aux_sym_5167.AuxNs416.AuxNs4374

namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry aux_sym_5167.V.aux_sym_956 AuxNs4374

theorem aux_lem_2601 : AuxNs4374 := by
  intro k _ V D K D' A ω a f hK hD hA hω x
  obtain ⟨b, hxb, U, hxU, h, h_step_19085, hreg⟩ := hω x
  have hu := hD U h x hxU h_step_19085
  have aux_sym_6589 := hA b x hxb
  set g := algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU h)
  set t := V.coord 0 / V.coord b
  have h_step_29063 : AuxNs1037 x (g * t ^ a * f * K.eqn x) := by
    refine (hK.2 x _).1 ?_
    have := aux_lem_30254 hreg
    rwa [smul_smul] at this
  have hg0 : g ≠ 0 := fun h0 => hu.1 (by rw [h0, zero_div])
  have aux_sym_9449 : t ≠ 0 := fun h0 => aux_sym_6589.1 (by rw [h0, zero_div])
  rw [aux_eq_lem_11748 a hg0 aux_sym_9449]
  exact (aux_sym_5398 x).mul_mem ((aux_sym_5398 x).mul_mem h_step_29063 hu.2.2) ((aux_sym_5398 x).pow_mem aux_sym_6589.2.2 a)

end aux_sym_5167.AuxNs416
