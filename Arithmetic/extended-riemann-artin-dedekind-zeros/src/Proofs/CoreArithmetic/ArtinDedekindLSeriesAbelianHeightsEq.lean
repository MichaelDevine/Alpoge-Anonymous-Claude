module

public import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def IsAbelianHeightsEqPred152 (c : ZetaLSeriesNs6 K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.IdealSuppSchemeStruct then s - 1 else 1) * c.lseriesCoeffDef s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def IsIdealCoprimeNePred (c : ZetaLSeriesNs6 K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end ZetaLSeriesNs6

def ArtinGaloisStruct504 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : ZetaLSeriesNs6 K), c.IsAbelianHeightsEqPred152

namespace ArtinGaloisNs1706.ConvexMeasureNs108

def IsNormProdExistsPred4 (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end ArtinGaloisNs1706.ConvexMeasureNs108

end ArtinDedekindLSeries
