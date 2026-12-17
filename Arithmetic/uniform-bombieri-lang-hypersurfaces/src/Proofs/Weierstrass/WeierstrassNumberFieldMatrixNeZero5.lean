module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField2
import Proofs.General.AuxLemmas1051
import Proofs.Weierstrass.WeierstrassMatrixLinIndep6
import Proofs.Weierstrass.WeierstrassMatrixLinIndep3

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem zmod_ne_zero_of_weierstrass_ring_hom_lem {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      aux_sym_10519 τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → zmodComplexDef_17 k p v τ = auxDef_5486 k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, aux_sym_6739, he, hr, hx⟩ :=
    weierstrass_zmod_ne_zero_of_prime_lem_3 aux_lem_12242 aux_lem_8709 (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, aux_sym_6739⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v aux_sym_6589 => ?_⟩
  · rw [eq_of_complex_lem_93 aux_lem_26786.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := weierstrass_eq_of_zmod_complex_lem p Λ τ rfl v
    have hP : Λ.weierstrassP (zmodComplexDef_19 p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v aux_sym_6589, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change zmodComplexDef_17 0 p v τ = auxDef_5486 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [auxDef_5486, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change zmodComplexDef_17 1 p v τ = auxDef_5486 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [auxDef_5486, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change zmodComplexDef_17 2 p v τ = auxDef_5486 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [auxDef_5486, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end AuxNs3019.AuxNs273
