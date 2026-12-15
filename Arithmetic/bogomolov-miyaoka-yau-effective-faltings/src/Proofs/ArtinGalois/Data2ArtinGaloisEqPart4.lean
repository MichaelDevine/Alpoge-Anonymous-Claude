import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_4488 : IsArtinGaloisEqPred370 := by
  intro IsMatrixLinearExistsPred212 sp core_arithmetic_eq_lem_16174 en matrix_linear_le_lem_368 deriv_norm_integral_le_lem_2 I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 _ _ k₀ F₀ ArtinGaloisStruct462 _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := IsMatrixLinearExistsPred212.clear I U k₀ φ κ a hφ halg ⊤ _ ((IsMatrixLinearExistsPred212.mon k₀ ⊤).prod ℕ (convex_measure_le_of_zmod_lem n₀ n₁) _ fun w _ =>
    (IsMatrixLinearExistsPred212.mat k₀ (Fin M) ⊤ _ (fun τ => (val_prod_le_lem Q (e w)).map τ.φ) _ (fun i j => (IsMatrixLinearExistsPred212.alg k₀ ⊤).atom _ trivial)
      ((matrix_linear_le_lem_368 k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, deriv_norm_integral_le_lem_2 _ _ k₀ F₀ ArtinGaloisStruct462 _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, artin_galois_eventually_lem_88 sp hl hσ hX hQ,
    artin_galois_eventually_lem_108 hσ hX Q, (eventually_all_finset (convex_measure_le_of_zmod_lem n₀ n₁)).mpr fun w _ => artin_galois_eventually_lem_14 hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h1 F hF
  refine ⟨m, m1, log_sum_prod_exists_lem, fun v core_arithmetic_eq_lem_15176 hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have tensorPower (w : ℕ) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) := core_arithmetic_eq_lem_16174 ArtinGaloisStruct462 (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := artin_galois_le_lem_296 hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.coreArithmeticDef_826.1.mono (artin_galois_le_lem_296 hf.low.2.1 hf.low.2.2 hw).2) h3 (LinearRecurrenceNs4.convex_measure_mem_lem_12 (h2.basis w hw).1)
  simp only [h4] at tensorPower
  have pos (w : ℕ) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((tensorPower w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) :=
    ((IsMatrixLinearExistsPred212.polynomial_rings_eq_lem_4394 ArtinGaloisStruct462 (Fin M) _ ((val_prod_le_lem Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : coreArithmeticDef_98 v ((val_prod_le_lem Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (abelian_heights_eq_lem_2914 v core_arithmetic_eq_lem_15176)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := tensorPower w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (IsMatrixLinearExistsPred212.defect ArtinGaloisStruct462 (Fin M) _ v _ _ core_arithmetic_eq_lem_15176 fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 core_arithmetic_eq_lem_15176 hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end Arithmetic2.Parshin.Data2
