module
public import Proofs.AbelianHeights.ConvexMeasureNs62Abs238
import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40
import Proofs.AbelianHeights.CorollariesAbelianHeights418
import Proofs.AbelianHeights.CorollariesZmodIffPred4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem inj_zmod_exists_of_prime_lem {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      discrMatrixDef τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → absZmodDef_24 k p v τ = absDef_238 k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, core_arithmetic_eq_of_has_deriv_lem, he, hr, hx⟩ :=
    inj_zmod_exists_of_prime_lem_2 zeta_lseries_eq_lem_36 core_arithmetic_eq_lem_6788 (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, core_arithmetic_eq_of_has_deriv_lem⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v core_arithmetic_eq_lem_15176 => ?_⟩
  · rw [abelian_heights_eq_lem_244 core_arithmetic_eq_lem_20694.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := abelian_heights_eq_of_zmod_lem_44 p Λ τ rfl v
    have hP : Λ.weierstrassP (IsZmodIffPred4 p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v core_arithmetic_eq_lem_15176, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change absZmodDef_24 0 p v τ = absDef_238 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [absDef_238, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change absZmodDef_24 1 p v τ = absDef_238 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [absDef_238, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change absZmodDef_24 2 p v τ = absDef_238 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [absDef_238, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end Corollaries.ConvexMeasureNs62
