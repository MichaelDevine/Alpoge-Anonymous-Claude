import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CTensorPowerPart2
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs1764.C

theorem IsCoreArithmeticExistsPred526 (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (artin_galois_prop_lem_2082 : UniformPoints2.C.IsAbsExistsPred184) (artin_galois_eq_lem_3022 : UniformPoints2.C.IsValAbsExistsPred) : UniformPoints2.C.IsValExistsPred30 := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T artin_galois_mem_lem_526 hb ⟨convexMeasureDef_642, y, g, tb, matrixLinearDef_936, hg⟩ ⟨j, tr⟩ hT
  have rr := (matrix_linear_iff_lem_1256 k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := artin_galois_prop_lem_2082 k K fg σ z D f ι b μ w artin_galois_mem_lem_526 hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := matrix_linear_prop_of_matrix_lem f val_iff_lem_160 val_exists_lem_172 (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ artin_galois_mem_lem_526.choose_spec (fun Φ => matrix_linear_mem_of_mvpoly_poly_lem_134 f matrix_linear_eq_lem_10120 core_arithmetic_eq_of_matrix_lem_476 convexMeasureDef_642 tb matrixLinearDef_936 fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (UniformPoints2.C.submoduleAbsDef_18 D μ) (fun m => (rr m).2.1 artin_galois_mem_lem_526) (fun m g => ((rr m).1 g).1) pu (UniformPoints2.C.CoreArithmeticNs1070 k)
    fun O u i T v p s => ((artin_galois_eq_lem_3022 k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148 _, a7⟩
end UniformPoints2.MatrixLinearNs1764.C
