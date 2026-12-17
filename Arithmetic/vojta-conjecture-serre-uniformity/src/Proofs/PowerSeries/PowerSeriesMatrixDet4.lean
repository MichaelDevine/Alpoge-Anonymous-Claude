module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def matrixTraceZmodDef_2 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ZMod p := (X * Y.adjugate).trace

noncomputable def matrixZmodExpDef (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if matrixTraceZmodDef_2 X ψ = 0 then exp (-2 * π * m / √p) else 0) +
    (if ∃ k : ZMod p, X = k • ψ then exp (-2 * π * m / (p * √p)) else 0)

noncomputable def auxDef_11477 (h_step_5050 h_step_17928 : ℕ → ℝ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if matrixTraceZmodDef_2 X ψ = 0 then h_step_5050 m else 0) + (if ∃ k : ZMod p, X = k • ψ then h_step_17928 m else 0)

noncomputable def matrixZmodExpDef_2 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if matrixTraceZmodDef_2 X ψ = 0 then exp (-(m : ℝ) / √p) else 0) +
    (if ∃ k : ZMod p, X = k • ψ then exp (-(m : ℝ) / (p * √p)) else 0)

def AuxNs5506 (t : ZMod p) (N₀ m₀ : ℕ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  10 ^ 7 ≤ N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ, ψ.det = t →
    (∀ X, AuxNs6518 p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = if matrixTraceZmodDef_2 X ψ = 0 then N₀ else 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * matrixZmodExpDef ψ X m / 2000 ≤ c ψ (-(m : ℤ)) X ∧
        (c ψ (-(m : ℤ)) X : ℝ) ≤ 40 * N₀ * matrixZmodExpDef_2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ * (u⁻¹ : GL (Fin 2) (ZMod p))) m
        ((u : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

def matrixDetZmodDef_2 (h_step_5050 h_step_17928 : ℕ → ℝ) (t : ZMod p) (N₀ m₀ : ℕ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ) : Prop :=
  ∀ ψ, ψ.det = t → ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    9999 / 10000 * (N₀ * auxDef_11477 h_step_5050 h_step_17928 ψ X m) ≤ c ψ (-(m : ℤ)) X ∧
      (c ψ (-(m : ℤ)) X : ℝ) ≤ 10001 / 10000 * (N₀ * auxDef_11477 h_step_5050 h_step_17928 ψ X m)

def AuxNs6365 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 →
    ∃ N₀ m₀ c F, AuxNs5506 (p := p) t N₀ m₀ c F

def matrixZmodPrimeDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) X,
      ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * ZMod.stdAddChar (matrixTraceZmodDef_2 Y Z) * f Z =
        f (-X)) ∧
    ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 → ∀ X,
      ∑ Y, (if matrixTraceZmodDef_2 Y ψ = 0 then ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) else 0) =
        (p : ℂ) ^ 3 * (if ∃ k : ZMod p, X = k • ψ then 1 else 0)

def powerSeriesFinsetSumDef : Prop :=
  ∀ (A : Type) [CommRing A] (ι : Type) (s : Finset ι) (a : ι → A) (k : ι → ℕ) (e : ι → ℤ)
    (u : ι → (PowerSeries A)ˣ), (∀ i, 0 < k i) →
    (∀ i, (u i : PowerSeries A) = 1 - PowerSeries.C (a i) * PowerSeries.X ^ k i) →
    PowerSeries.X *
        PowerSeries.derivative (R := A) ((∏ i ∈ s, u i ^ e i : (PowerSeries A)ˣ) : PowerSeries A) =
      ((∏ i ∈ s, u i ^ e i : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.mk fun n =>
        -∑ i ∈ s, if 0 < n ∧ k i ∣ n then (e i * k i : A) * a i ^ (n / k i) else 0

def zmodPrimeDef_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p) N₀ m₀ c F, 37 ≤ p → t ≠ 0 →
    AuxNs5506 (p := p) t N₀ m₀ c F →
    ∃ N A r b β n m R, AuxNs1031 t N A r b β n m R

end AuxNs3019
