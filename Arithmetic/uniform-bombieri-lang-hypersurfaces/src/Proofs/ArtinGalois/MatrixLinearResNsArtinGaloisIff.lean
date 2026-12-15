import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.MatrixLinear.MatrixLinearResNsResMatrixLinear1292

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearResNs
open IntermediateField GT ArtinGaloisNs3042 Submodule Set
open DynamicalSetting (ArtinGaloisStruct462)

theorem artin_galois_iff_lem_76 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ IsSubmoduleAbsExistsPred2 φ G ↔ ∃ g ∈ G, (g, b) ∈ matrixLinearDef_1292 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, matrix_linear_iff_lem_474.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (matrix_linear_iff_lem_474.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem artin_galois_eq_lem_24 : UniformBounds.IsPolynomialRingsEqPred164 := by
  intro matrixLinearDef_1116 val_abs_ne_zero_lem_4 _ core_arithmetic_eq_of_matrix_lem_476 matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_234 model fin step Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s fg tb val_iff_lem_160 mvpoly_poly_ideal_mem_lem_34 lo hc hs gt
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  have := submoduleDef_248 ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (range s))
  have hc' := fun c => matrix_linear_iff_lem_474.2 (hc c)
  have hs' := fun j => matrix_linear_iff_lem_474.2 (hs j)
  obtain ⟨b, a, y', hy, b'⟩ := frames val_abs_ne_zero_lem_4 fg tb val_iff_lem_160 mvpoly_poly_ideal_mem_lem_34 hc' hs'
  obtain ⟨D, f, -⟩ := (matrixLinearDef_1116 Ω L (fg.top Ω) κ y b).1
  obtain ⟨Δ, f', -⟩ := (matrixLinearDef_1116 _ S gt.1 κ y' b').1
  obtain ⟨M, x', θ, e, N, finrankDef_12⟩ := model _ S gt.1 κ y' Δ f' gt
  choose x hx using fun m => mvpoly_poly_ideal_mem_lem_34 (x' m)
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 core_arithmetic_eq_of_matrix_lem_476 matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_234 fin f (fun m => (x m).1) (N + e * (Fintype.card κ + 1)) ((Fintype.card κ + 1) * e) fun J =>
    ⟨(Fintype.card κ * J + 1) * e, Nat.mul_pos (Nat.succ_pos _) finrankDef_12.pos, by nlinarith [Nat.zero_le (Fintype.card κ * e), Nat.zero_le (e * J)], ?_⟩
  obtain ⟨g, li, m⟩ := ideal_mem_of_mvpoly_poly_lem (k := ArtinGaloisStruct462) (F := fun w => IsSubmoduleIffPred18 D w fun O => ht (fun m => (x m).1) O ^ (N + e * (Fintype.card κ + 1))) (polynomialRingsDef_528 hc' hs')
    (fun _ _ h => mvpoly_poly_exists_of_ideal_prime_lem hc' tb val_iff_lem_160.2.1 hs' a h) b'.1 finrankDef_12
    (fun c p => (ArtinGaloisStruct12 (fun m => matrix_linear_iff_lem_474.2 ⟨(x m).2, hx m⟩) _ c p).imp fun _ q => ⟨submodule_iff_lem_30.2 fun O _ => core_arithmetic_eq_zero_lem_680.2 (q.1 O), q.2⟩)
    (fun ρ w c h r p => (artin_galois_iff_lem_76.1 (step Ω L S τ κ t y i O φ s y' D Δ fg tb val_iff_lem_160 mvpoly_poly_ideal_mem_lem_34 lo hc hs (fun j => matrix_linear_iff_lem_474.1 (hy j)) f f' M _ x' ρ _ w c
      (fun r p => artin_galois_iff_lem_76.2 ((h r p).imp fun _ q => ⟨submodule_iff_lem_30.1 q.1, q.2⟩)) r p)).imp fun _ q => ⟨submodule_iff_lem_30.2 q.1, q.2⟩) J
  exact ⟨g, li, fun α => submodule_iff_lem_30.1 (m α)⟩
end UniformBounds.MatrixLinearResNs
