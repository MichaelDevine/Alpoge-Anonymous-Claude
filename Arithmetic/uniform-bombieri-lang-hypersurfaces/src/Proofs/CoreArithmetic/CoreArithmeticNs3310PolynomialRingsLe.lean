module

public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.PolynomialRingsNs106WeightedHomogMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open WittSubspaceNs424 Arithmetic2.V.PolynomialRingsNs106

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have coreArithmeticDef_2274 : id ≤ G := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2)).le.trans (hG.1.2 c) |>.trans' (by simp)
  calc G b ≤ G^[98] (G b) := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := hG.2 b

theorem abelian_heights_eq_lem_2538 : AbelianHeightsNs478 := by
  intro polynomial_rings_prop_lem_2038 G G' hG hN n σ ν B _ _ _ _ _ _ β ρ hcard h_step_hyp_47216 F _ _ x v h0 diff_det_eq_of_matrix_lem_6 h_sum_hyp_218 htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (h_step_hyp_47216 i).1 }
  have hS : S.ConvexMeasureNs48 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    polynomial_rings_prop_lem_2038 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hG.1.2 n))
      (fun _ => by positivity) fun lead hlead => hN S lead n hlead hcard h_step_hyp_47216
  exact hS.mono (C' := fun d => (G' (n + d) : ℝ)) (polynomial_rings_le_lem_1000 hG n)
    (fun d => by exact_mod_cast polynomial_rings_le_lem_1000 hG (n + d)) F x v ⟨h0, diff_det_eq_of_matrix_lem_6, h_sum_hyp_218, htan⟩

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
