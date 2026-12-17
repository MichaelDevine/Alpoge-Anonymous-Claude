module
public import Proofs.Polynomial.PolyAlgHomComplex3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial Matrix

def AuxNs4572 : Prop := ∀ (r : ℕ) (G H : ℚ[X][X]), Irreducible G → ¬ G ∣ H → polyCoeffDef_27 G r →
  polyCoeffDef_27 H r → {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 3 : ℕ)

def matrixDef_231 : Prop := ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin N) ℤ) (A : ℝ), 1 ≤ A → (∀ i k, |(M i k : ℝ)| ≤ A) →
  (∃ v : Fin N → ℚ, v ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)) *ᵥ v = 0) →
    ∃ w : Fin N → ℤ, w ≠ 0 ∧ M *ᵥ w = 0 ∧ ∀ k, |(w k : ℝ)| ≤ (N.factorial : ℝ) * A ^ N

def auxDef_3714 (r : ℕ) : ℕ := 16 * r ^ 3 + ((r + 1) ^ 2).factorial + 2 * r * (r + 1) ^ 2

def AuxNs2421 : Prop := ∀ (r : ℕ) (G : ℚ[X][X]) (X : ℝ), Irreducible G → polyCoeffDef_27 G r → 1 ≤ X →
  (auxDef_3714 r : ℝ) < (polyDef_192 G X).ncard → ∃ c : ℚ, c ≠ 0 ∧
    polyCoeffDef_41 (C (C c) * G) (auxDef_3714 r * (X + 1) ^ auxDef_3714 r)

def AuxNs2060 : Prop := ∀ G : ℚ[X][X], Irreducible G → 0 < G.natDegree →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (t y : K), AuxNs3019.AuxNs6255.AuxNs6188 G t y

def polyAlgHomDef_9 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  polyAlgHomComplexDef_2 G → AuxNs3019.AuxNs6255.AuxNs6188 G t y → ∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x

def polyAlgHomDef_13 : Prop := ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K),
  AuxNs3019.AuxNs6255.AuxNs6188 G t y → (∀ x : K, IsAlgebraic ℚ x → ∃ c : ℚ, algebraMap ℚ K c = x) →
    AuxNs3019.AuxNs6255.AuxNs699 ℚ K

def AuxNs4842 : Prop := ∀ G : ℚ[X][X], polyAlgHomComplexDef_2 G → Irreducible G

def polyDef_67 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ G : ℚ[X][X], Irreducible G → polyCoeffDef_27 G r →
  (∃ g, 2 ≤ g ∧ auxDef_11259 G g) → {p : ℤ × ℤ | G.evalEval (p.1 : ℚ) (p.2 : ℚ) = 0}.encard ≤ B

def polyExpDef_2 : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), polyCoeffDef_27 G r →
    polyCoeffDef_41 G (Real.exp (A * J)) → AuxNs3019.AuxNs6255.AuxNs6188 G t y → AuxNs3019.AuxNs6255.AuxNs699 ℚ K →
      AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K = 0 → polyDef_210 G r → ((polyDef_192 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def polyExpDef : Prop := ∀ (r : ℕ) (A δ : ℝ), 0 < δ → ∃ J₀ : ℝ, ∀ J, J₀ ≤ J →
  ∀ (G : ℚ[X][X]) (K : Type) [Field K] [Algebra ℚ K] (t y : K), polyCoeffDef_27 G r →
    polyCoeffDef_41 G (Real.exp (A * J)) → AuxNs3019.AuxNs6255.AuxNs6188 G t y → AuxNs3019.AuxNs6255.AuxNs699 ℚ K →
      AuxNs3019.AuxNs6255.aux_sym_2928 ℚ K = 1 → ((polyDef_192 G (Real.exp J)).ncard : ℝ) ≤ Real.exp (δ * J)

def polyDef_57 : Prop := ∀ (G : ℚ[X][X]) (a b x y : ℚ), (shift G a b).evalEval x y = G.evalEval (x + a) (y + b)

def polyDef_99 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (r : ℕ), polyCoeffDef_27 G r → polyCoeffDef_27 (shift G a b) r

def AuxNs922 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ), polyAlgHomComplexDef_2 G → polyAlgHomComplexDef_2 (shift G a b)

def AuxNs1016 : Prop := ∀ (G : ℚ[X][X]) (a b : ℚ) (g : ℕ), auxDef_11259 G g → auxDef_11259 (shift G a b) g

def AuxNs968 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (X : ℝ), polyAlgHomComplexDef_2 G →
  polyCoeffDef_27 G r → polyDef_210 G r → 1 ≤ X → ((polyDef_192 G X).ncard : ℝ) ≤ C * X ^ ε

def polyDef_58 : Prop := ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  polyAlgHomComplexDef_2 G → polyCoeffDef_27 G r → (∃ g, 1 ≤ g ∧ auxDef_11259 G g) → 1 ≤ N →
    ((polyDef_78 G a b N).ncard : ℝ) ≤ C * N ^ ε

def auxDef_8521 : Prop :=
  AuxNs4842 → AuxNs2060 → polyAlgHomDef_9 → polyAlgHomDef_13 →
    ∀ G : ℚ[X][X], polyAlgHomComplexDef_2 G → 0 < G.natDegree → ∃ g, auxDef_11259 G g

def AuxNs511 : Prop := AuxNs4572 → matrixDef_231 → AuxNs2421

def auxDef_12752 : Prop := AuxNs3019.AuxNs6255.numberFieldPolyFinrankDef_62 → polyDef_67

def polyDef_190 : Prop := AuxNs4842 → (∀ G : ℚ[X][X], polyAlgHomComplexDef_2 G → 0 < G.natDegree → ∃ g, auxDef_11259 G g) →
  AuxNs2421 → polyDef_67 → polyExpDef_2 → polyExpDef → AuxNs968

def auxDef_7128 : Prop := AuxNs4842 → polyDef_57 → polyDef_99 → AuxNs922 → AuxNs1016 →
  AuxNs2421 → polyDef_67 → polyExpDef → polyDef_58

end aux_sym_5167.AuxNs6785.AuxStruct209
