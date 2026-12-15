import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open NumberField Height Module AdmissibleAbsValues

namespace AbelianHeightsNs236

lemma witt_subspace_prop_lem_728 {F : Type} [Field F] [AdmissibleAbsValues F] {ι : Type} [Finite ι] {x : ι → F}
    (hx : x ≠ 0) : (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := F) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

lemma abelian_heights_le_lem_1088 {F : Type} [Field F] {κ : Type} [Fintype κ] (v : AbsoluteValue F ℝ) (b : κ → F) :
    max 1 (⨆ i, v (b i)) ≤ ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) := by
  have hbdd : BddAbove (Set.range fun j => v (Sum.elim (fun _ : Unit => (1 : F)) b j)) :=
    Finite.bddAbove_range _
  refine max_le ?_ ?_
  · simpa using le_ciSup hbdd (Sum.inl ())
  · exact Real.iSup_le (fun i => by simpa using le_ciSup hbdd (Sum.inr i))
      (Real.iSup_nonneg fun j => v.nonneg _)

end AbelianHeightsNs236

open AbelianHeightsNs236 in
theorem abelian_heights_eq_lem_1430 : AbelianHeightsNs236 := by
  intro F _ _ ι κ _ _ u b A E hA h_mem_hyp_368 hnon
  set w : Unit ⊕ κ → F := Sum.elim (fun _ => 1) b
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    have h1 := logHeight_nonneg w
    have h2 : 0 ≤ Real.log A := Real.log_nonneg hA
    positivity
  have hw0 : w ≠ 0 := fun h => one_ne_zero (congrFun h (Sum.inl ()))
  have hM (v : AbsoluteValue F ℝ) : 0 ≤ ⨆ j, v (w j) := Real.iSup_nonneg fun j => v.nonneg _
  have deriv_coeff_nat_deg_le_lem_6 (v : AbsoluteValue F ℝ) : max 1 (⨆ i, v (b i)) ^ E ≤ (⨆ j, v (w j)) ^ E :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (abelian_heights_le_lem_1088 v b) E
  have h_mem_hyp_3844 : ∀ v ∈ archAbsVal (K := F), ⨆ k, v (u k) ≤ A * (⨆ j, v (w j)) ^ E := fun v core_arithmetic_eq_lem_15176 =>
    Real.iSup_le (fun k => (h_mem_hyp_368 v core_arithmetic_eq_lem_15176 k).trans (mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6 v) h_ne_zero_hyp_1368.le))
      (mul_nonneg h_ne_zero_hyp_1368.le (pow_nonneg (hM v) E))
  have h1 : (archAbsVal.map fun v => ⨆ k, v (u k)).prod ≤
      A ^ finrank ℚ F * (archAbsVal.map fun v => ⨆ j, v (w j)).prod ^ E := by
    calc _ ≤ (archAbsVal.map fun v => A * (⨆ j, v (w j)) ^ E).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun k => v.nonneg _) h_mem_hyp_3844
      _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow,
          ← totalWeight, totalWeight_eq_finrank]
  have h2 : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k, v.val (u k) ≤
      (∏ᶠ v : nonarchAbsVal (K := F), ⨆ j, v.val (w j)) ^ E := by
    rw [finprod_pow (witt_subspace_prop_lem_728 hw0)]
    exact finprod_le_finprod₀ (witt_subspace_prop_lem_728 hu) (fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      ((witt_subspace_prop_lem_728 hw0).pow E) fun v =>
        Real.iSup_le (fun k => (hnon v.val v.2 k).trans (deriv_coeff_nat_deg_le_lem_6 v.val)) (pow_nonneg (hM _) E)
  have hu' : mulHeight u ≤ A ^ finrank ℚ F * mulHeight w ^ E := by
    rw [Height.mulHeight_eq hu, Height.mulHeight_eq hw0, mul_pow, ← mul_assoc]
    exact mul_le_mul h1 h2 (finprod_nonneg fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      (mul_nonneg (pow_nonneg h_ne_zero_hyp_1368.le _) (pow_nonneg (Multiset.prod_nonneg fun x hx => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx; exact hM v) _))
  calc logHeight u = Real.log (mulHeight u) := rfl
    _ ≤ Real.log (A ^ finrank ℚ F * mulHeight w ^ E) := Real.log_le_log (mulHeight_pos u) hu'
    _ = _ := by
      rw [Real.log_mul (pow_pos h_ne_zero_hyp_1368 _).ne' (pow_pos (mulHeight_pos w) E).ne', Real.log_pow, Real.log_pow]
      rfl

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
