module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq13

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem alg_hom_zmod_ne_zero_of_weierstrass_lem_2
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (aux_sym_7253 : zmodDef_293) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569) (aux_sym_5952 : auxDef_3268)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (hj : 0 ≤ aux_sym_7900 v (aux_sym_4971 W)) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
      w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  set e₀ : Fin 2 → ZMod p := ![1, 0] with he₀
  set e₁ : Fin 2 → ZMod p := ![0, 1] with he₁
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h₀ : e₀ ≠ 0 := fun h => h1 (by simpa [he₀] using congrFun h 0)
  have h₁ : e₁ ≠ 0 := fun h => h1 (by simpa [he₁] using congrFun h 1)
  have h₀₁ : e₀ ≠ e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  have h_step_7806 : e₀ ≠ -e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  set X : (Fin 2 → ZMod p) → L := fun a => (P.e a).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hD0 : w.valuation L D ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ((map_ne_zero _).2 hΔ))
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hlt : ∀ a, a ≠ 0 → w.valuation L (X a ^ 12) < w.valuation L D := by
    intro a ha
    have h := lt_of_le_of_ne (alg_hom_le_of_weierstrass_ring_hom_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp
      hζ P hwv h_step_35262 hj a ha) (aux_sym_8036 a ha)
    rw [map_div₀] at h
    calc w.valuation L (X a ^ 12)
        = w.valuation L (X a ^ 12) / w.valuation L D * w.valuation L D := by
          rw [div_mul_cancel₀ _ hD0]
      _ < 1 * w.valuation L D := mul_lt_mul_of_pos_right h (zero_lt_iff.2 hD0)
      _ = w.valuation L D := one_mul _
  have hU := alg_hom_eq_of_weierstrass_ring_hom_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp hζ P hwv h_step_35262 hj
    e₀ e₁ h₀ h₁ h₀₁ h_step_7806
  have hsub : (P.e e₀).xRep 0 - (P.e e₁).xRep 0 = X e₀ - X e₁ := by
    simp only [hX]; ring
  rw [hsub, map_div₀, div_eq_one_iff_eq hD0] at hU
  have hmax := Valuation.map_sub (w.valuation L) (X e₀) (X e₁)
  rw [map_pow] at hU
  rcases le_total (w.valuation L (X e₀)) (w.valuation L (X e₁)) with h | h
  · rw [max_eq_right h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₁ h₁) (not_lt.2 this)
  · rw [max_eq_left h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₀ h₀) (not_lt.2 this)

end AuxNs3019
