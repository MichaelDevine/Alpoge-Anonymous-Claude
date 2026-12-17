import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_4207 : auxDef_11095 := by
  intro hC hD hK k F _ _ _ _ X hg Q Δ hΔ n
  obtain ⟨hz, -⟩ := ((hK k F X hg Q).2 Δ hΔ.1).2
  set z := Q.Y.x - algebraMap Q.Φ Q.G (Δ.val Q.Y.x) with h_step_4499
  have hDz : Q.Y.D z = 1 := by
    rw [h_step_4499, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
  have hlast := (hD Q.Φ Q.G Q.Y Δ z hz).2
  rw [hDz, inv_one, one_smul] at hlast
  have iter : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F) (m : ℕ),
      (⇑Q.Y.D)^[m] (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l • Q.j ((⇑X.D)^[m] (q l)) := by
    intro α s c q m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul, Q.frame.2]
  have aux_sym_1515 : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.aux_decl_218 0 (∑ l ∈ s, c l • Q.j (q l)) ∧ Δ.val (∑ l ∈ s, c l • Q.j (q l)) = ∑ l ∈ s, c l * Q.i (q l) := by
    intro α s c q
    refine ⟨Δ.sum_mem_of_finset_lem_38 hC.aux_sym_3120 s 0 _ fun l _ => ?_, ?_⟩
    · rw [Algebra.smul_def]
      simpa using Δ.aux_sym_1014 hC.aux_sym_7194 (Δ.aux_sym_1816 hC.fld_124 (c l)) (hΔ.1 (q l))
    · apply Δ.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      have e1 : ∑ l ∈ s, c l • Q.j (q l) - algebraMap Q.Φ Q.G (∑ l ∈ s, c l * Q.i (q l)) =
          ∑ l ∈ s, algebraMap Q.Φ Q.G (c l) * (Q.j (q l) - algebraMap Q.Φ Q.G (Q.i (q l))) := by
        simp only [Algebra.smul_def, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [e1]
      refine Δ.sum_mem_of_finset_lem_38 hC.aux_sym_3120 s 1 _ fun l _ => ?_
      have h1 := Δ.aux_sym_1310 hC.aux_sym_7926 (hΔ.1 (q l))
      rw [hΔ.2 (q l)] at h1
      simpa using Δ.aux_sym_1014 hC.aux_sym_7194 (Δ.aux_sym_1816 hC.fld_124 (c l)) h1
  have key : ∀ {α : Type} (s : Finset α) (c : α → Q.Φ) (q : α → F),
      Δ.aux_decl_218 n (∑ l ∈ s, c l • Q.j (q l)) ↔ ∀ m < n, ∑ l ∈ s, c l * Q.i ((⇑X.D)^[m] (q l)) = 0 := by
    intro α s c q
    rw [(hlast _ (aux_sym_1515 s c q).1).2 n]
    refine forall_congr' fun m => imp_congr_right fun _ => ?_
    rw [iter, (aux_sym_1515 s c (fun l => (⇑X.D)^[m] (q l))).2]
  refine ⟨fun s => ?_, fun r c q => key Finset.univ c q⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset s
  have hι : Q.ι (S.sum fun x => x.1 ⊗ₜ[k] x.2) = ∑ x ∈ S, Q.i x.1 • Q.j x.2 := by
    simp only [map_sum, AuxNs161.alg_hom_eq_lem_187, Algebra.smul_def]
  rw [aux_iff_lem_205, hι, key S (fun x => Q.i x.1) Prod.snd]
  refine forall_congr' fun m => imp_congr_right fun _ => ?_
  have e2 : Q.i (aux_sym_7426 X.D m (S.sum fun x => x.1 ⊗ₜ[k] x.2)) = ∑ x ∈ S, Q.i x.1 * Q.i ((⇑X.D)^[m] x.2) := by
    simp only [map_sum, eq_of_derivation_lem_311, map_mul]
  rw [← e2]
  exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff Q.i.toRingHom Q.i.toRingHom.injective).1 h⟩

end aux_sym_5167.AuxNs6291.AuxNs417
