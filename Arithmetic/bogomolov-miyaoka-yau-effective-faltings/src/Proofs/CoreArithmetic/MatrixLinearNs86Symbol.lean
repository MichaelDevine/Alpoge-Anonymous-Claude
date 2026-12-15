import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic368

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

namespace CoreArithmeticNs1688

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem symbol (hL : LinearRecurrenceNs64) (hC : IsMatrixLinearIffPred34) (hA : IsMatrixLinearExistsPred214) (hO : IsMatrixLinearExistsPred52) (X : Frame k F) (n : ℤ)
    (z : Place k F → F) (hz : ∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1) (Y : WittSubspaceNs1120 k F (Place k F))
    (hc : ∀ P i q, Y.c P i q = coeff_eq_lem_6 X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) q) ∧
      Y.LinearRecurrenceSymbolsNs n T fun P i => P.mvpoly_poly_tot_deg_exists_lem (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, h_step_hyp_23160⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (mvpoly_poly_val_exists_lem X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.suppSumProdDef (i - n * X.K P) g := fun P i g => by
    simp only [WittSubspaceNs1120.G, hc]
    exact core_arithmetic_iff_lem_582 hC X n (hz P) i g
  have hα : ∀ P i, P.mvpoly_poly_tot_deg_exists_lem (z P) i (f * X.D (z P)) = coeff_eq_lem_6 X (-1) (z P) P i f := fun P i => by
    simp only [coeff_eq_lem_6, zpow_neg_one, div_inv_eq_mul]
  have hB := fin_place_ne_of_inj_lem hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← h_step_hyp_23160] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.nat_deg_exists_lem (mvpoly_poly_val_exists_lem X f (z P)))).toNat with h_step_hyp_57466
  have hN : ∀ P : Place k F, P.suppSumProdDef (1 - N) (mvpoly_poly_val_exists_lem X f (z P)) := fun P => by
    by_cases h : P.suppSumProdDef 0 (mvpoly_poly_val_exists_lem X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.nat_deg_exists_lem (mvpoly_poly_val_exists_lem X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.nat_deg_exists_lem (mvpoly_poly_val_exists_lem X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.nat_deg_exists_lem (mvpoly_poly_val_exists_lem X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.nat_deg_exists_lem (mvpoly_poly_val_exists_lem X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f)
      map_add' := fun a b => by simp only [sum_eq_lem_6, map_add]; ring
      map_smul' := fun c a => by
        simp only [sum_eq_lem_6, h_step_hyp_23160, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P h_step_hyp_56208 g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have IsSumExistsPred28 : P.suppSumProdDef 0 (mvpoly_poly_val_exists_lem X f (z P)) := by simpa using h_step_hyp_56208
    rw [hG, zero_sub] at hg ⊢
    exact (h3 IsSumExistsPred28 g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [WittSubspaceNs1120.m, hc, ht]
    show coeff_eq_lem_6 X n (z P) P j (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) _) = _
    rw [h5, h_step_hyp_23160]
  · simpa only [hα] using supp_eq_lem_44 hL hC X z hz (-1) f

end CoreArithmeticNs1688

theorem core_arithmetic_eq_lem_9332 : IsMatrixLinearEqPred674 := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : WittSubspaceNs1120 k F (Place k F) :=
    { c := fun P i => CoreArithmeticNs1688.coreArithmeticDef_368 hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => CoreArithmeticNs1688.supp_eq_lem_44 hL hC X z hz n q
      dual := fun P i j => CoreArithmeticNs1688.matrix_linear_eq_lem_12280 hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.suppSumProdDef (i - n * X.K P) q := fun P i q =>
    CoreArithmeticNs1688.core_arithmetic_iff_lem_582 hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    CoreArithmeticNs1688.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := CoreArithmeticNs1688.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [WittSubspaceNs1120.matrix_linear_eq_lem_8884]; exact hq y hy⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
