module
public import Proofs.Galois.GaloisNumberFieldLe2
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasurableExpNnreal2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_896 (w : AuxNs1686 L) (c₁ k : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (sc' : AuxStruct286) : Prop :=
  sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
    sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
    sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
    sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.AuxNs3444 c₁ sc' g

structure aux_sym_7425 (w : AuxNs1686 L) (c c₁ k : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (aux_sym_3147 : κ → ℕ)
    [∀ α, NeZero (aux_sym_3147 α)] (aux_sym_9753 : ℕ) [NeZero aux_sym_9753] where
  sc : AuxStruct286
  sc₁ : AuxStruct286
  g : aux_sym_6503
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  aux_sym_7415 : w.AuxNs3444 c sc g
  fld_2507 : sc.T⁻¹ ≤ g.η
  σ : L ≃ₐ[ℚ] L
  q₀ : Nat.Primes
  p₀ : aux_sym_360 L
  fld_739 : p₀.1.P = q₀
  fld_364 : (q₀ : ℕ) ∈ primeDef_167 L
  fld_2985 : (q₀ : ℝ) ≤ sc.T
  card_le : (Fintype.card κ : ℝ) ≤ sc.T
  Lp : ℕ
  aux_sym_8806 : κ → AuxStruct14 g Lp
  iA : κ → ℕ
  aux_sym_6470 : κ → ℕ
  aux_sym_8480 : g.K ≤ 2 * Lp
  exp_fld_15 : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  tiles : ∀ α, Lp ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K
  fld_478 : ∀ α i, iA α ≤ i → i < aux_sym_6470 α → (aux_sym_8806 α).aux_sym_8806 i = 1
  fld_1446 : ∀ α i, aux_sym_6470 α ≤ i → (aux_sym_8806 α).aux_sym_8806 i = 0
  fld_350 : ∀ α, (aux_sym_8806 α).n ≤ sc.n
  Qs : Finset Nat.Primes
  fld_1685 : ∀ Q ∈ Qs, aux_sym_8606 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧
    ∀ α, 3 * (g.β * Real.exp (aux_sym_6470 α * g.η)) ≤ Q * (g.β * Real.exp (iA α * g.η))
  u : κ → ℕ
  v' : κ → ℕ
  v₁ : ℕ
  z : ℝ
  fld_1219 : ∀ α, aux_sym_3147 α = w.m0 * (∏ Q ∈ Qs, (Q : ℕ)) * u α * v₁
  fld_713 : ∀ α, aux_sym_9753 = aux_sym_3147 α * v' α
  fld_2973 : ∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((aux_sym_8806 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ u α
  fld_1641 : sc.T ^ c ≤ (v₁ : ℝ)
  fld_2682 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ)
  log_card_fld_2 : (Fintype.card w.D : ℝ) * Real.log aux_sym_9753 ≤ z
  aux_sym_7790 : z ≤ sc.T
  aux_sym_4873 : ∀ α, w.AuxNs3805 sc₁ 1 (aux_sym_3147 α) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α))
  JB : ∀ α, w.AuxNs3805 sc σ aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))
  R : ℝ
  aux_sym_2868 : ℝ
  aux_sym_2374 : ℝ
  ε : ℝ
  fld_2269 : w.AuxNs5885 aux_sym_4873 R aux_sym_2868 ε
  fld_2788 : w.AuxNs5885 JB R aux_sym_2374 ε
  fld_1170 : 1 ≤ R
  fld_1215 : R ^ c ≤ g.β
  fld_2223 : aux_sym_2868 ≤ sc.G
  fld_1637 : aux_sym_2374 ≤ sc.G
  fld_412 : 0 ≤ ε
  aux_sym_4997 : ε ≤ 1
  Ps : Finset (aux_sym_360 L)
  fld_2683 : ∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.aux_sym_9065 < (p.1.P : ℕ) ∧
    ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧
    (∀ α, 16 * (g.β * Real.exp (aux_sym_6470 α * g.η)) ≤ (p.1.P : ℕ) * (g.β * Real.exp (iA α * g.η))) ∧ p.1.P ∉ Qs
  s : κ → aux_sym_360 L → ℝ
  aux_sym_3442 : aux_sym_360 L → ℝ
  aux_sym_2501 : ∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T
  aux_sym_842 : ∀ α p, s α p ≤ aux_sym_3442 p
  fld_1562 : ∀ p, 0 ≤ aux_sym_3442 p
  a₂ : ℝ
  fld_720 : g.β / sc.T ≤ a₂
  fld_1901 : a₂ ≤ g.β * sc.T
  exp_fld_2 : ∀ α, g.β * Real.exp (aux_sym_6470 α * g.η) ≤ a₂
  sc' : AuxStruct286
  aux_sym_1257 : AuxStruct286
  aux_sym_5316 : AuxStruct286
  aux_sym_10786 : AuxStruct286
  inner' : auxDef_896 w c₁ 20 sc g sc'
  fld_2165 : auxDef_896 w c₁ k sc g aux_sym_5316
  n₁' : aux_sym_1257.n = 1
  ω₁' : aux_sym_1257.ω = sc'.ω
  T₁' : aux_sym_1257.T = sc'.T
  e₁' : aux_sym_1257.e = sc'.e
  τ₁' : aux_sym_1257.τ = sc'.τ
  aux_sym_3778 : aux_sym_1257.G = sc'.G
  fld_640 : aux_sym_1257.lo = sc'.lo
  Y₁' : aux_sym_1257.Y = sc'.Y
  fld_873 : aux_sym_10786.n = 1
  fld_367 : aux_sym_10786.ω = aux_sym_5316.ω
  fld_1499 : aux_sym_10786.T = aux_sym_5316.T
  fld_2801 : aux_sym_10786.e = aux_sym_5316.e
  fld_2200 : aux_sym_10786.τ = aux_sym_5316.τ
  fld_2457 : aux_sym_10786.G = aux_sym_5316.G
  fld_273 : aux_sym_10786.lo = aux_sym_5316.lo
  fld_36 : aux_sym_10786.Y = aux_sym_5316.Y
  N : ℕ
  aux_sym_2120 : 0 < N
  aux_sym_3267 : sc'.T ^ c₁ ≤ N
  aux_sym_9794 : (N : ℝ) ≤ sc'.T ^ c₁ + 1

end aux_sym_9833.Field.AuxNs305
