module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

def polyCoeffDef_27 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ i j, r < i + j → (G.coeff i).coeff j = 0

def polyCoeffDef_41 (G : ℚ[X][X]) (A : ℝ) : Prop :=
  ∀ i j, ∃ c : ℤ, (G.coeff i).coeff j = c ∧ |(c : ℝ)| ≤ A

def auxDef_12187 (G : ℚ[X][X]) (r : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), ((G.coeff i).coeff (r - i) : ℝ) * u ^ (r - i) * v ^ i

def polyDef_210 (G : ℚ[X][X]) (r : ℕ) : Prop := ∀ u v : ℝ, (u, v) ≠ 0 → auxDef_12187 G r u v ≠ 0

def polyDef_192 (G : ℚ[X][X]) (X : ℝ) : Set (ℤ × ℤ) :=
  {p | |(p.1 : ℝ)| ≤ X ∧ |(p.2 : ℝ)| ≤ X ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def polyDef_78 (G : ℚ[X][X]) (a b : ℤ) (N : ℝ) : Set (ℤ × ℤ) :=
  {p | a ≤ p.1 ∧ ((p.1 - a : ℤ) : ℝ) ≤ N ∧ b ≤ p.2 ∧ ((p.2 - b : ℤ) : ℝ) ≤ N ∧ G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}

def polyAlgHomComplexDef_2 (G : ℚ[X][X]) : Prop := Irreducible (G.map (mapRingHom (algebraMap ℚ ℂ)))

def auxDef_11259 (G : ℚ[X][X]) (g : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K),
    AuxNs3019.AuxNs6255.AuxNs6188 G t y ∧ AuxNs3019.AuxNs6255.AuxNs699 ℚ K ∧ AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K = g

def shift (G : ℚ[X][X]) (a b : ℚ) : ℚ[X][X] := (G.map (compRingHom (X + C a))).comp (X + C (C b))

end aux_sym_5167.AuxNs6785.AuxStruct209
