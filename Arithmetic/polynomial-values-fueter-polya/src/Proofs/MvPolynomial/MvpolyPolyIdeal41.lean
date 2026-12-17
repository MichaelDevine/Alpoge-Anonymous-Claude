module
public import Proofs.Polynomial.PolyMatrixAlgHom6
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

def mvpolyPolyAevalDef_8 {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def AuxNs5628 (V : ℕ → ℕ) : Prop := ∀ g m : ℕ, m ≤ g → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ g) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ mvpolyPolyAevalDef_8 I x) →
      (T.card : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def auxDef_14113 (G : ℚ[X][X]) : MvPolynomial (Fin 2) ℚ :=
  G.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

def AuxNs2416 : Prop := ∀ (S : Type) [CommRing S] [Algebra ℚ S] (G : ℚ[X][X]) (s t : S),
  MvPolynomial.aeval ![s, t] (auxDef_14113 G) = G.eval₂ (eval₂RingHom (algebraMap ℚ S) s) t

def AuxNs2147 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ), polyCoeffDef_27 G r → (auxDef_14113 G).totalDegree ≤ r

def AuxNs2710 : Prop := ∀ G : ℚ[X][X], G ≠ 0 →
  ringKrullDim (MvPolynomial (Fin 2) ℚ ⧸ Ideal.span {auxDef_14113 G}) ≤ 1

def AuxNs6348 : Prop := ∀ (G : ℚ[X][X]) (g : ℕ) (p q : ℚ[X]), polyAlgHomComplexDef_2 G → auxDef_11259 G g → 1 ≤ g →
  G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def polyRingHomAlgHomDef_14 : Prop := ∀ (G : ℚ[X][X]) (r : ℕ) (p q : ℚ[X]), polyCoeffDef_27 G r →
  polyDef_210 G r → G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ[X]) p) q = 0 → p.natDegree = 0 ∧ q.natDegree = 0

def polyDef_143 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (a b : ℤ) (N : ℝ),
  polyAlgHomComplexDef_2 G → polyCoeffDef_27 G r → (∃ e, 1 ≤ e ∧ auxDef_11259 G e) → 1 ≤ N →
    ((polyDef_78 G a b N).ncard : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ)

def polyDef_160 (V : ℕ → ℕ) : Prop := ∀ (r g : ℕ), r ≤ g → 2 ≤ g → ∀ (G : ℚ[X][X]) (X : ℝ), G ≠ 0 →
  polyCoeffDef_27 G r → polyDef_210 G r → 1 ≤ X → ((polyDef_192 G X).ncard : ℝ) ≤ V g * X ^ (1 / (g + 1) : ℝ)

def AuxNs6308 : Prop := ∀ V : ℕ → ℕ, AuxNs5628 V → polyDef_57 → polyDef_99 → AuxNs922 →
  AuxNs1016 → AuxNs2416 → AuxNs2147 → AuxNs2710 → AuxNs6348 → polyDef_143 V

def auxDef_3577 : Prop := ∀ V : ℕ → ℕ, AuxNs5628 V → AuxNs2416 → AuxNs2147 → AuxNs2710 →
  polyRingHomAlgHomDef_14 → polyDef_160 V

def auxDef_6981 : Prop := ∀ V : ℕ → ℕ, polyDef_143 V → polyDef_58

def auxDef_2063 : Prop := ∀ V : ℕ → ℕ, polyDef_160 V → AuxNs968

def auxDef_3550 : Prop := ∀ m r : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ r) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ mvpolyPolyAevalDef_8 I x) →
      (T.card : ℝ) ≤ C * X ^ ε

def auxDef_4942 : Prop := ∀ V : ℕ → ℕ, AuxNs5628 V → auxDef_3550

end aux_sym_5167.AuxNs6785.AuxStruct209
