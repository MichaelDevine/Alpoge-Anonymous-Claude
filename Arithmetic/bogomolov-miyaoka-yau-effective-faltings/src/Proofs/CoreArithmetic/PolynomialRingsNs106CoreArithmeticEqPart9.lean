import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_3218 : IsMatrixLinearEqPred1558 := by
  intro hC hD hK k F _ _ _ _ X hg Q Δ hΔ n
  obtain ⟨hz, -⟩ := ((hK k F X hg Q).2 Δ hΔ.1).2
  set z := Q.Y.x - algebraMap Q.Φ Q.G (Δ.val Q.Y.x) with h_step_hyp_5108
  have hDz : Q.Y.D z = 1 := by
    rw [h_step_hyp_5108, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
  have hlast := (hD Q.Φ Q.G Q.Y Δ z hz).2
  rw [hDz, inv_one, one_smul] at hlast
  have iter : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F) (m : ℕ),
      (⇑Q.Y.D)^[m] (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l • Q.j ((⇑X.D)^[m] (q l)) := by
    intro α s c q m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul, Q.frame.2]
  have zmodDef_48 : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.suppSumProdDef 0 (∑ l ∈ s, c l • Q.j (q l)) ∧ Δ.val (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l * Q.i (q l) := by
    intro α s c q
    refine ⟨Δ.sum_mem_lem_1008 hC.artinGaloisDef_482 s 0 _ fun l _ => ?_, ?_⟩
    · rw [Algebra.smul_def]
      simpa using Δ.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Δ.artin_galois_eq_lem_1500 hC.val_fld_270 (c l)) (hΔ.1 (q l))
    · apply Δ.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      have e1 : ∑ l ∈ s, c l • Q.j (q l) - algebraMap Q.Φ Q.G (∑ l ∈ s, c l * Q.i (q l)) =
          ∑ l ∈ s, algebraMap Q.Φ Q.G (c l) * (Q.j (q l) - algebraMap Q.Φ Q.G (Q.i (q l))) := by
        simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [e1]
      refine Δ.sum_mem_lem_1008 hC.artinGaloisDef_482 s 1 _ fun l _ => ?_
      have h1 := Δ.matrix_linear_prop_lem_254 hC.val_fld_4816 (hΔ.1 (q l))
      rw [hΔ.2 (q l)] at h1
      simpa using Δ.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Δ.artin_galois_eq_lem_1500 hC.val_fld_270 (c l)) h1
  have key : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.suppSumProdDef n (∑ l ∈ s, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l ∈ s, c l * Q.i ((⇑X.D)^[m] (q l)) = 0 := by
    intro α s c q
    rw [(hlast _ (zmodDef_48 s c q).1).2 n]
    refine forall_congr' fun m => imp_congr_right fun _ => ?_
    rw [iter, (zmodDef_48 s c (fun l => (⇑X.D)^[m] (q l))).2]
  refine ⟨fun s => ?_, fun r c q => key Finset.univ c q⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset s
  have hι : Q.ι (S.sum fun x => x.1 ⊗ₜ[k] x.2) = ∑ x ∈ S, Q.i x.1 • Q.j x.2 := by
    simp only [map_sum, MatrixLinearLinearNs.matrix_linear_eq_lem_6696, Algebra.smul_def]
  rw [mvpoly_poly_submodule_eq_zero_lem, hι, key S (fun x => Q.i x.1) Prod.snd]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have e2 : Q.i (artinGaloisDef_1108 X.D m (S.sum fun x => x.1 ⊗ₜ[k] x.2)) = ∑ x ∈ S, Q.i x.1 * Q.i ((⇑X.D)^[m] x.2) := by
    simp only [map_sum, matrix_linear_eq_lem_5928, map_mul]
  rw [← e2]
  exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff Q.i.toRingHom Q.i.toRingHom.injective).1 h⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
