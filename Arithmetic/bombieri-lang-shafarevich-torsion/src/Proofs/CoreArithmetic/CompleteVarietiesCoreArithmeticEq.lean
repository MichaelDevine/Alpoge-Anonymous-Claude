module
public import Proofs.MatrixLinear.MatrixLinearNs1138MatrixLinearNot
public import Proofs.ArtinGalois.MatrixLinearNs1138ArtinGaloisExists
public import Proofs.CoreArithmetic.MatrixLinearNs1138FinrankProdEq

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open SchemesCurvesPointsNs

theorem core_arithmetic_eq_lem_9320 : MatrixLinearNs1138 := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (MatrixLinearNs1138.IsAbsExistsPred276 A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := MatrixLinearNs1138.artin_galois_exists_lem_554 hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := MatrixLinearNs1138.artin_galois_exists_lem_396 A hA
    exact MatrixLinearNs1138.core_arithmetic_exists_lem_884 A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (MatrixLinearNs1138.matrix_linear_not_lem_14 hP hE hD hC A hy)

end Arithmetic2.CompleteVarieties
