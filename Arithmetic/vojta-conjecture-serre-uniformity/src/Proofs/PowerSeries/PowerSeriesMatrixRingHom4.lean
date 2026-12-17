module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.Complex.ComplexEq2
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.PowerSeries.PowerSeriesComplexNorm
public import Proofs.PowerSeries.PowerSeriesComplexDeriv2
public import Proofs.PowerSeries.PowerSeriesComplexCoeff
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassPowerSeriesZmodLe2
public import Proofs.PowerSeries.PowerSeriesSubringZmod4
public import Proofs.PowerSeries.PowerSeriesRingHomComplexEq

@[expose] public section

namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def powerSeriesComplexDef (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def powerSeriesZmodComplexDef_2 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * powerSeriesZmodComplexDef p v

private theorem of_power_series_complex_lem_2 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : AuxNs1619 p A f φ) (hfg : ∀ τ, f τ = g τ) : AuxNs1619 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem of_power_series_complex_lem_4 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : AuxNs1619 p A f φ) : AuxNs1619 p A (fun τ => -f τ) (-φ) := by
  refine of_power_series_complex_lem_2 ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.aux_lem_188 (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem complex_of_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (aux_sym_6589 : v ≠ 0) :
    AuxNs1619 p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * weierstrassZmodComplexDef p v τ)
      (powerSeriesZmodComplexDef_2 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (power_series_complex_of_zmod_lem p v aux_sym_6589).aux_lem_188 (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [powerSeriesZmodComplexDef_2, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem complex_of_power_series_zmod_lem (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (aux_sym_6589 : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : AuxNs1619 p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : AuxNs1619 p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : AuxNs1619 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    AuxNs1619 p p (fun τ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ)
      (powerSeriesComplexDef k e₄ e₆ d (powerSeriesZmodComplexDef_2 p v)) := by
  have hp : 0 < p := (aux_lem_19523 p).pos
  have aux_sym_5944 := complex_of_zmod_lem_2 p v aux_sym_6589
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine of_power_series_complex_lem_2 (of_power_series_complex_lem_4 (((hd.mul hp h₄).mul hp h₆).mul hp aux_sym_5944)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [aux_sym_3180, zmodComplexDef_17, complex_eq_lem_166, complex_eq_lem_381, complex_eq_lem_548]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine of_power_series_complex_lem_2 ((hd.mul hp (h₄.pow hp 2)).mul hp (aux_sym_5944.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [aux_sym_3180, zmodComplexDef_17, complex_eq_lem_166, complex_eq_lem_548]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine of_power_series_complex_lem_2 (of_power_series_complex_lem_4 ((hd.mul hp h₆).mul hp (aux_sym_5944.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [aux_sym_3180, zmodComplexDef_17, complex_eq_lem_381, complex_eq_lem_548]
    push_cast
    norm_num
    field_simp
    ring

private theorem power_series_coeff_iff_of_subring_lem {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem power_series_coeff_mem_of_complex_lem (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (aux_sym_5944 : ∀ n, PowerSeries.coeff n Z ∈ aux_sym_540 p) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesComplexDef k e₄ e₆ d Z) ∈ aux_sym_540 p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (aux_sym_540 p).subtype).range := fun e =>
    power_series_coeff_iff_of_subring_lem.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := power_series_coeff_iff_of_subring_lem.2 aux_sym_5944
  revert n
  rw [← power_series_coeff_iff_of_subring_lem]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem power_series_ring_hom_lem (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeriesComplexDef k e₄ e₆ d Z) =
      powerSeriesComplexDef k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [powerSeriesComplexDef, map_neg, map_mul, hi]
  | 1 => simp only [powerSeriesComplexDef, map_mul, map_pow, hi]
  | 2 => simp only [powerSeriesComplexDef, map_neg, map_mul, map_pow, hi]

private theorem power_series_ring_hom_eq_of_zmod_lem (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (powerSeriesZmodComplexDef_2 p v) = powerSeriesZmodComplexDef_2 p ![s * v 0, v 1] := by
  have hζ : zmodComplexDef_20 p ^ p = 1 := by
    rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((zmodComplexDef_20 p ^ (v 0).val)⁻¹) = (zmodComplexDef_20 p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [powerSeriesZmodComplexDef_2, powerSeriesZmodComplexDef_2, map_mul, PowerSeries.map_C, powerSeriesZmodComplexDef, powerSeriesZmodComplexDef,
    power_series_ring_hom_eq_lem, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem aux_lem_29546 : zmodComplexDef_3 := by
  intro k p _ v aux_sym_6589
  have hp : 0 < p := (aux_lem_19523 p).pos
  obtain ⟨e₄, h₄⟩ := power_series_complex_exists_lem p hp
  obtain ⟨e₆, h₆⟩ := power_series_complex_exists_lem_2 p hp
  obtain ⟨d, -, hd⟩ := power_series_complex_eq_lem p hp
  have h := complex_of_power_series_zmod_lem k p v aux_sym_6589 e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (powerSeriesComplexDef k e₄ e₆ d (powerSeriesZmodComplexDef_2 p v)),
    power_series_coeff_mem_of_complex_lem k p e₄ e₆ d _ (fun n => ?_), h.aux_sym_7205 hp, fun τ => h τ⟩
  rw [powerSeriesZmodComplexDef_2, PowerSeries.coeff_C_mul]
  exact power_series_complex_mem_of_zmod_lem_2 p v aux_sym_6589 n

theorem aux_lem_1020 : ringHomZmodComplexDef := by
  intro k p _ v s σ β β' aux_sym_6589 hs hσ hβ hβ' n
  have hp : 0 < p := (aux_lem_19523 p).pos
  obtain ⟨e₄, h₄⟩ := power_series_complex_exists_lem p hp
  obtain ⟨e₆, h₆⟩ := power_series_complex_exists_lem_2 p hp
  obtain ⟨d, -, hd⟩ := power_series_complex_eq_lem p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have h_step_51736 : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact aux_sym_6589 (funext fun i => by fin_cases i <;> simp [h_step_51736, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), AuxNs6518 p p f γ →
      AuxNs1619 p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := AuxNs1619.aux_lem_392 hp (toQ _ _ hβ) (complex_of_power_series_zmod_lem k p v aux_sym_6589 e₄ e₆ d h₄ h₆ hd)
  have e₂ := AuxNs1619.aux_lem_392 hp (toQ _ _ hβ') (complex_of_power_series_zmod_lem k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← power_series_ring_hom_eq_of_zmod_lem p v s σ hσ, ← power_series_ring_hom_lem, PowerSeries.coeff_map]
  rfl

end AuxNs3019.AuxNs345
