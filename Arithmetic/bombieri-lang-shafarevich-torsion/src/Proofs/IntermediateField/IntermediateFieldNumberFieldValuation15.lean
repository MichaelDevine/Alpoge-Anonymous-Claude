import Mathlib

namespace IntermediateFieldNumberFieldNs11

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev aux_sym_4014 := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra aux_sym_4014 F]

def aux_sym_360 := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : aux_sym_4014, a ≠ 0 → v (algebraMap aux_sym_4014 F a) = 1}

def AuxNs3968 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : aux_sym_360 F →₀ ℤ, N ≤ D.degree →
  (finrank aux_sym_4014 (Submodule.span aux_sym_4014 {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def auxDef_9401 (G : MvPolynomial (Fin 2) aux_sym_4014) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc aux_sym_4014, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_4014 F) (x y : F) (g : ℕ),
      Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ AuxNs3968 F g

noncomputable def aux_sym_10417 {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def aux_sym_6738 (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def aux_sym_6549 {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def AuxNs1608 (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * aux_sym_6549 x + c

def aux_sym_270 (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def aux_sym_8606 [Primcodable aux_sym_4014] : Prop := (Computable₂ fun a b : aux_sym_4014 => a + b) ∧ Computable₂ fun a b : aux_sym_4014 => a * b

def computableListAevalDef : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, auxDef_9401 (map (Int.castRingHom aux_sym_4014) (aux_sym_10417 g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, aux_sym_6738 n c →
      ∀ x y : ℚ, aeval ![x, y] (aux_sym_10417 g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def AuxNs2679 : Prop :=
  ∀ [Primcodable aux_sym_4014], aux_sym_8606 → ∃ (E : List (List aux_sym_4014) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, auxDef_9401 (aux_sym_10417 l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014),
      e ≤ n → aux_sym_270 n K → AuxNs1608 K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (aux_sym_10417 l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def computableDef_141 : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → aux_sym_6738 n (C n)

def aux_sym_4781 : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], aux_sym_270 n K → AuxNs1608 K n (C n)

def computableListAevalDef_2 : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, auxDef_9401 (map (Int.castRingHom aux_sym_4014) (aux_sym_10417 g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (aux_sym_10417 g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def auxDef_269 : Prop :=
  ∀ [Primcodable aux_sym_4014], aux_sym_8606 → ∃ A : aux_sym_4014 × List (List aux_sym_4014) →. List (aux_sym_4014 × aux_sym_4014), Partrec A ∧
    ∀ α l, auxDef_9401 (aux_sym_10417 l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (aux_sym_10417 l) = 0

def auxDef_255 : Prop :=
  (∃ _ : Primcodable aux_sym_4014, aux_sym_8606) ∧ computableListAevalDef ∧ AuxNs2679 ∧ (computableDef_141 → computableListAevalDef_2) ∧ (aux_sym_4781 → auxDef_269)

end IntermediateFieldNumberFieldNs11
