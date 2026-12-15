module
public import Proofs.CoreArithmetic.CorollariesMatrixZmodMatrixPart2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev matrixZmodDef_32 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev primeDef_196 (p : ℕ) := matrixZmodDef_32 p → ℤ → matrixZmodDef_32 p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def zmodPrimeDef_14 (p : ℕ) [Fact p.Prime] : matrixZmodPrimeDef p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def zmodZmodDef_224 (a : ℤ) (b : ZMod p) (d : ℤ) : matrixZmodDef_32 p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def injDegDef (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (zmodZmodDef_224 a b d)

noncomputable def prodZmodDef (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ injDegDef c ψ a b d

noncomputable def sumZmodDef_16 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (injDegDef c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def sumZmodDef_18 (k : Fin 2) (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then zmodZmodDef_224 (x.1 + 1 : ℕ) x.2 0
      else zmodZmodDef_224 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def sumZmodDef (k : Fin 2) (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * injDegDef c ψ a b d

noncomputable def combinatoricsGraphDef_172 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-sumZmodDef 0 c ψ m₀) * qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) *
    prodZmodDef c ψ m₀ τ₁ τ₂ * Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂)

noncomputable def combinatoricsGraphDef_58 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-sumZmodDef 1 c ψ m₀) * prodZmodDef c ψ m₀ τ₁ τ₂ *
    Complex.exp (sumZmodDef_16 c ψ τ₁ τ₂ + sumZmodDef_18 0 c ψ τ₁)

noncomputable def discrDef_8 (k : Fin 2) (ψ : matrixZmodDef_32 p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def combinatoricsGraphDef_224 (ψ : matrixZmodDef_32 p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def sumDef_356 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def discrDef_4 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * combinatoricsGraphDef_172 c ψ m₀ τ₁ τ₂ ^ 24 *
    (discrDef_8 0 ψ τ₁ * discrDef_8 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (discrMatrixDef τ₁ - discrMatrixDef τ₂) ^ sumDef_356 c ψ m₀

def combinatoricsGraphDef_222 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((combinatoricsGraphDef_224 ψ : ℤ) + p) - 24 * sumZmodDef 0 c ψ m₀

def combinatoricsGraphDef_288 (k : Fin 2) (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * sumZmodDef k c ψ m₀ - N₀ * ((combinatoricsGraphDef_224 ψ : ℤ) - p) - p * sumDef_356 c ψ m₀

noncomputable def combinatoricsGraphDef_574 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (matrixZmodPrimeDef p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (zmodPrimeDef_14 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * injDegDef c ψ a b d).toNat

noncomputable def sumZmodDef_20 (F : matrixZmodDef_32 p → matrixZmodDef_32 p → ℍ → ℂ) (ψ Y : matrixZmodDef_32 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def CoreArithmeticNs978 (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : matrixZmodPrimeDef p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def mvpolyPolyMvpolyDef_148 (c : primeDef_196 p) (ψ : matrixZmodDef_32 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def detSumZmodDef (c : primeDef_196 p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_32 p => ψ.det = t), mvpolyPolyMvpolyDef_148 c ψ Y.adjugate

structure ComplexAnalyticNs148 (c : primeDef_196 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → matrixZmodPrimeDef p) (n : ℕ) (m : matrixZmodDef_32 p → Fin r → Fin r → matrixZmodPrimeDef p)
    (R : matrixZmodDef_32 p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, PolynomialRingsNs2194 p A (b i) fun k => β i k
  prop_fld_472 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : matrixZmodPrimeDef p ≃+* matrixZmodPrimeDef p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  convex_measure_eq_of_cont_lem_46 : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  matrix_linear_le_of_mvpoly_poly_lem_2 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, CombinatoricsGraphNs160 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : matrixZmodPrimeDef p) (G : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → discrMatrixDef τ₁ ≠ discrMatrixDef τ₂ →
    R ψ τ₁ τ₂ = discrDef_4 c ψ m₀ N₀ τ₁ τ₂
  matrix_linear_eq_lem_7640 : ∀ ψ, ψ.det = t → A = (combinatoricsGraphDef_288 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (matrixZmodPrimeDef p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * combinatoricsGraphDef_574 c ψ m₀)

end Corollaries
