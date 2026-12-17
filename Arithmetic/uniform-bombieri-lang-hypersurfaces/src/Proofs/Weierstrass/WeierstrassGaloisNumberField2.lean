module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def auxDef_5486 {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem eq_of_ring_hom_lem_110 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (auxDef_5486 k c₄ c₆ b₂ x) = auxDef_5486 k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [auxDef_5486, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_zero_lem_2038 (k : Fin 3) (τ : ℍ) : zmodComplexDef_17 k p 0 τ = 0 := by
  fin_cases k <;> simp [zmodComplexDef_17, weierstrassZmodComplexDef, aux_sym_728, PeriodPair.weierstrassP_zero]

def aux_sym_3792 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (zmodComplexDef_17 k p v τ₁) = zmodComplexDef_17 k p (S.mulVec v) τ₂

def AuxNs2036 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ S.det.val ∧ aux_sym_3792 σ τ₁ τ₂ S

structure AuxNs4573 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  aux_sym_2496 : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = zmodComplexDef_20 p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = aux_sym_10519 (τ a)
  fld_2317 : ∀ a k v, ι (ξ a k v) = zmodComplexDef_17 k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      zmodComplexDef_17 k p v (τ a) = auxDef_5486 k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    AuxNs2036 σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end AuxNs3019.AuxNs273
