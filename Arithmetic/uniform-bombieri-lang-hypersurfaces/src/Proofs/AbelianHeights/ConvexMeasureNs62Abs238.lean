module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def absDef_238 {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem abelian_heights_eq_lem_694 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (absDef_238 k c₄ c₆ b₂ x) = absDef_238 k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [absDef_238, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem matrix_zmod_eq_zero_lem_14 (k : Fin 3) (τ : ℍ) : absZmodDef_24 k p 0 τ = 0 := by
  fin_cases k <;> simp [absZmodDef_24, zmodZmodDef_50, polynomialRingsDef_88, PeriodPair.weierstrassP_zero]

def CoreArithmeticNs1500 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (absZmodDef_24 k p v τ₁) = absZmodDef_24 k p (S.mulVec v) τ₂

def AbelianHeightsNs176 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (zmodDef_408 p) = zmodDef_408 p ^ S.det.val ∧ CoreArithmeticNs1500 σ τ₁ τ₂ S

structure AbelianHeightsNs388 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  galois_finrank_exists_lem_2 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = zmodDef_408 p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = discrMatrixDef (τ a)
  prop_fld_1828 : ∀ a k v, ι (ξ a k v) = absZmodDef_24 k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      absZmodDef_24 k p v (τ a) = absDef_238 k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    AbelianHeightsNs176 σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end Corollaries.ConvexMeasureNs62
