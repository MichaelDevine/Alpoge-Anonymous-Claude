module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def MatrixLinearNs232 : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def core_arithmetic_eq_lem_2900 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def genus : ℕ := finrank k (core_arithmetic_eq_lem_2900 k K)

def points_2 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure IsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height_2 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, AbcStatement.ht ((G.coeff i).coeff j)

def IsNcardExistsPred : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → genus F K = g → (points_2 F K).encard ≤ B

def IsDiscrFinrankLogExistsPred10 : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → genus F K = g → N < (points_2 F K).encard →
      ∃ (G : F[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G n ∧ height_2 G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def IsNcardExistsPred48 : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, MatrixLinearNs232 F (K i) ∧ genus F (K i) = g ∧ N < (points_2 F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def IsFinrankNcardExistsPred4 : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], MatrixLinearNs232 F K → genus F K = g → (points_2 F K).encard ≤ B

def IsFinrankNcardAbsExistsPred4 : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), MatrixLinearNs232 F K → 2 ≤ genus F K → IsModel G t y →
    DegreeLe G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def NatDegStruct12 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → IsModel (X ^ 2 - C f) t y → MatrixLinearNs232 k K ∧ genus k K = (f.natDegree - 1) / 2

def FinrankSubmoduleStruct4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], MatrixLinearNs232 k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + genus k K = n * finrank k⟮t⟯ K + 1

open Arithmetic2.V in
def IsComputableEqPred : Prop :=
  ((∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => C * (1 + L)) → IsNcardExistsPred) ∧
  ((IsLogHeightDiscrFinrankExistsPred12 Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred10 ∧ IsNcardExistsPred48) ∧
  ((∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C) → IsFinrankNcardExistsPred4 ∧ IsFinrankNcardAbsExistsPred4)

end Corollaries.Curves
