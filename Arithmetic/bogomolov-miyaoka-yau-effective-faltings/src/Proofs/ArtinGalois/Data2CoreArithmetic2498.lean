import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem coreArithmeticDef_2498 : IsCoreArithmeticEqPred1928 := by
  intro IsMatrixLinearExistsPred212 sp en matrix_linear_le_lem_368 matrixLinearDef_1624 K _ _ _ X s g L b hb hL
  refine ⟨fun hg h2 => (sum_exists_lem sp X hg h2).1, fun f hf => ?_⟩
  obtain ⟨M, Q, hQ⟩ := en ArtinGaloisStruct462 K X s b hb L
  obtain ⟨S, T, -, -, hS, hT, h⟩ := (IsMatrixLinearExistsPred212.trop ArtinGaloisStruct462 ⊤).neg _ ((IsMatrixLinearExistsPred212.trop ArtinGaloisStruct462 ⊤).log _
    (IsMatrixLinearExistsPred212.mat ArtinGaloisStruct462 (Fin M) ⊤ _ (fun τ => (val_prod_le_lem Q f).map τ.φ) _ (fun i j => (IsMatrixLinearExistsPred212.alg ArtinGaloisStruct462 ⊤).atom _ trivial)
      ((matrix_linear_le_lem_368 ArtinGaloisStruct462 ⊤).1 s M 1 b (fun j => (Q j).val X.x) (fun _ => trivial) fun _ => trivial)).1)
  obtain ⟨_, h1⟩ := (IsMatrixLinearExistsPred212.totals Unit (pure ()) ArtinGaloisStruct462 (fun _ => RingHom.id ArtinGaloisStruct462) Empty Empty.elim
    (TensorLiouvilleNs154.tensor_liouville_eq_lem_142 _ (B := fun _ => ArtinGaloisStruct462) fun _ => RingHom.id ArtinGaloisStruct462)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) S T hS hT _ h).exists
  refine ⟨S ∪ T, mvpoly_poly_lin_indep_le_lem (RingHom.id ArtinGaloisStruct462) S - mvpoly_poly_lin_indep_le_lem (RingHom.id ArtinGaloisStruct462) T, hf, fun E _ _ _ T' IsConvexMeasureExistsPred82 => ?_⟩
  simp only [matrixLinearDef_1624 ArtinGaloisStruct462 K X s b hb L 1 M Q g f one_pos hL hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 hf)]
  exact h1 E T' IsConvexMeasureExistsPred82

end Arithmetic2.Parshin.Data2
