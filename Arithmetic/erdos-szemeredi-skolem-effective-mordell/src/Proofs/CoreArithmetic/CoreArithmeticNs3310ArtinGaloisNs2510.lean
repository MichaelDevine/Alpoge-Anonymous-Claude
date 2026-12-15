module
public import Proofs.CoreArithmetic.CoreArithmeticNs3310ArtinGaloisNs198

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
open NumberField Module Polynomial AbcStatement Corollaries.Curves

def ArtinGaloisNs2510 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (G : k[X][X]) (t y : K), MatrixLinearNs232 k K → IsModel G t y → DegreeLe G n →
    (points_2 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (points_2 k K).encard + c) ∧ genus k K ≤ c

def IsCoreArithmeticEqPred626 : Prop := ArtinGaloisNs2510 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => C * (1 + L)) → (∀ d, IsFinrankNcardExistsPred10 n {d} fun C L => C * (1 + L)) → IsNcardExistsPred

def IsCoreArithmeticEqPred880 : Prop := ArtinGaloisNs2510 → ∀ n, IsConvexMeasureExistsPred10 n →
  (ConvexMeasureConeNs24 Set.univ fun C L => C * (1 + L)) → (IsFinrankNcardExistsPred10 n Set.univ fun C L => C * (1 + L)) → IsDiscrFinrankLogExistsPred10

def IsCoreArithmeticEqPred1318 : Prop := ArtinGaloisNs2510 → ArtinGaloisNs2138 → ∀ n, IsConvexMeasureExistsPred10 n →
  (∀ d, ConvexMeasureConeNs24 {d} fun C L => L + C) → (∀ d, IsFinrankNcardExistsPred10 n {d} fun C L => L + C) → IsFinrankNcardExistsPred4

def IsCoreArithmeticEqPred962 : Prop := ArtinGaloisNs2510 → IsFinrankNcardExistsPred4 → IsFinrankNcardAbsExistsPred4

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs3310
