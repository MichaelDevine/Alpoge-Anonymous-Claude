module
public import Proofs.ArtinGalois.CoreArithmeticNs3454PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open NumberField Module Polynomial Corollaries.Curves

def CoreArithmeticStruct206 : Prop := ∀ (F K K' : Type) [Field F] [Field K] [Algebra F K] [Field K'] [Algebra F K']
  (G : F[X][X]) (t y : K) (t' y' : K'), Corollaries.Curves.IsModel G t y → Corollaries.Curves.IsModel G t' y' →
    Nonempty (K ≃ₐ[F] K')

def AbsStruct84 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ H : ℝ, {a : F | AbcStatement.ht a ≤ H}.Finite) →
  ∀ (n : ℕ) (H : ℝ), {G : F[X][X] | DegreeLe G n ∧ height_2 G ≤ H}.Finite

def IsCoreArithmeticEqPred2536 : Prop := IsDiscrFinrankLogExistsPred10 → IsFinrankNcardAbsExistsPred2 → AbsStruct84 → CoreArithmeticStruct206 → IsNcardExistsPred48

def ArtinGaloisNs1018 : Prop := ∀ n : ℕ, ∃ γ : ℕ, ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  (G : F[X][X]) (t y : K), MatrixLinearNs232 F K → Corollaries.Curves.IsModel G t y → DegreeLe G n → Corollaries.Curves.genus F K ≤ γ

def ArtinGaloisNs2020 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X])
  (t y : K), MatrixLinearNs232 F K → Corollaries.Curves.IsModel G t y → G.IsPrimitive → ∀ a b : F, G.evalEval a b = 0 →
    (derivative G).evalEval a b ≠ 0 → ∃ O ∈ points_2 F K, t ∈ O ∧ y ∈ O ∧
      O.valuation (t - algebraMap F K a) < 1 ∧ O.valuation (y - algebraMap F K b) < 1

def CombinatoricsGraphNs348 : Prop := ∀ (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] (G : F[X][X]) (t y : K)
  (n : ℕ), Corollaries.Curves.IsModel G t y → DegreeLe G n → G.IsPrimitive →
    {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0}.encard ≤ n ^ 2 * (2 * n - 1)

def CoreArithmeticNs282 : Prop := IsFinrankNcardExistsPred4 → ArtinGaloisNs1018 → ArtinGaloisNs2020 → CombinatoricsGraphNs348 → IsFinrankNcardAbsExistsPred4

end Arithmetic2.CoreArithmeticNs3454
