import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart4

namespace Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville

def IsCoreArithmeticLePred52 : Prop := ∀ (T : Arithmetic2.WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.MatrixLinearNs126 → 0 < J → Arithmetic2.E.CoprimeLogStruct T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J ≤ 1

def IsPrimeLePred46 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def IsComputableEqPred22 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (Arithmetic2.E.constantM D P)

end Arithmetic2.E.CoreArithmeticNs2322
