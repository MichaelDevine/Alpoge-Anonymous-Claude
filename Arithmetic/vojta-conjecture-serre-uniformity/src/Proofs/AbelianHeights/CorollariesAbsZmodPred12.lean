module
public import Proofs.AbelianHeights.CorollariesIdealProdExists
public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve

def IsAbsZmodPropPred12 (p : ℕ) : Option (ZMod p) → Fin 2 → ZMod p
  | none => ![0, 1]
  | some t => ![1, t]

structure AbelianHeightsStruct50 {K : Type} [Field K] (val : Valuation K (WithZero (Multiplicative ℤ)))
    (W : WeierstrassCurve K) : Prop where
  a₁_eq : W.a₁ = 0
  a₂_eq : W.a₂ = 0
  a₃_eq : W.a₃ = 0
  prop_fld_2006 : val W.a₄ ≤ 1
  prop_fld_792 : val W.a₆ ≤ 1
  abelian_heights_eq_lem_1160 : val W.Δ = 1
  discr_eq_of_nat_deg_lem : val (2 : K) = 1
  prime_eq_lem_186 : val (3 : K) = 1

def AbelianHeightsNs280 {K : Type} [Field K] (val : Valuation K (WithZero (Multiplicative ℤ)))
    {W : WeierstrassCurve K} (T : W.toAffine.Point) : Prop :=
  T = 0 ∨ 1 < val (T.xRep 0)

def primeSpectrumDef_48 (F : Type) {L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (P : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | ∀ y : L, P.valuation L y ≤ 1 →
    P.valuation L (σ y - y) < 1 ∧ P.valuation L (σ⁻¹ y - y) < 1}
  mul_mem' {σ τ} hσ hτ y hy := by
    have key : ∀ a b : L ≃ₐ[F] L,
        (∀ z : L, P.valuation L z ≤ 1 → P.valuation L (a z - z) < 1) →
        (∀ z : L, P.valuation L z ≤ 1 → P.valuation L (b z - z) < 1) →
        P.valuation L (a (b y) - y) < 1 := by
      intro a b ha hb
      have hby : P.valuation L (b y) ≤ 1 := by
        have h : b y = (b y - y) + y := by ring
        rw [h]
        exact (Valuation.map_add _ _ _).trans (max_le (hb y hy).le hy)
      have h : a (b y) - y = (a (b y) - b y) + (b y - y) := by ring
      rw [h]
      exact Valuation.map_add_lt _ (ha _ hby) (hb y hy)
    refine ⟨key σ τ (fun z hz => (hσ z hz).1) (fun z hz => (hτ z hz).1), ?_⟩
    rw [mul_inv_rev]
    exact key τ⁻¹ σ⁻¹ (fun z hz => (hτ z hz).2) (fun z hz => (hσ z hz).2)
  one_mem' y _ := by simp
  inv_mem' {σ} hσ y hy := by simpa only [inv_inv] using (hσ y hy).symm

end Corollaries
