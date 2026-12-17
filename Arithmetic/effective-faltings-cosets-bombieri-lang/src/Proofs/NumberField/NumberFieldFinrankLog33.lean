import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open NumberField Height Module AdmissibleAbsValues

namespace AuxNs2856

lemma i_sup_lem_10 {F : Type} [Field F] [AdmissibleAbsValues F] {ι : Type} [Finite ι] {x : ι → F}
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

lemma i_sup_le_lem_26 {F : Type} [Field F] {κ : Type} [Fintype κ] (v : AbsoluteValue F ℝ) (b : κ → F) :
    max 1 (⨆ i, v (b i)) ≤ ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) := by
  have hbdd : BddAbove (Set.range fun j => v (Sum.elim (fun _ : Unit => (1 : F)) b j)) :=
    Finite.bddAbove_range _
  refine max_le ?_ ?_
  · simpa using le_ciSup hbdd (Sum.inl ())
  · exact Real.iSup_le (fun i => by simpa using le_ciSup hbdd (Sum.inr i))
      (Real.iSup_nonneg fun j => v.nonneg _)

end AuxNs2856

open AuxNs2856 in
theorem aux_lem_14508 : AuxNs2856 := by
  intro F _ _ ι κ _ _ u b A E hA h_step_4221 hnon
  set w : Unit ⊕ κ → F := Sum.elim (fun _ => 1) b
  have h_step_37854 : 0 < A := by linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [logHeight_zero]
    have h1 := logHeight_nonneg w
    have h2 : 0 ≤ Real.log A := Real.log_nonneg hA
    positivity
  have hw0 : w ≠ 0 := fun h => one_ne_zero (congrFun h (Sum.inl ()))
  have hM (v : AbsoluteValue F ℝ) : 0 ≤ ⨆ j, v (w j) := Real.iSup_nonneg fun j => v.nonneg _
  have aux_sym_5406 (v : AbsoluteValue F ℝ) : max 1 (⨆ i, v (b i)) ^ E ≤ (⨆ j, v (w j)) ^ E :=
    pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (i_sup_le_lem_26 v b) E
  have h_step_49274 : ∀ v ∈ archAbsVal (K := F), ⨆ k, v (u k) ≤ A * (⨆ j, v (w j)) ^ E := fun v aux_sym_6589 =>
    Real.iSup_le (fun k => (h_step_4221 v aux_sym_6589 k).trans (mul_le_mul_of_nonneg_left (aux_sym_5406 v) h_step_37854.le))
      (mul_nonneg h_step_37854.le (pow_nonneg (hM v) E))
  have h1 : (archAbsVal.map fun v => ⨆ k, v (u k)).prod ≤
      A ^ finrank ℚ F * (archAbsVal.map fun v => ⨆ j, v (w j)).prod ^ E := by
    calc _ ≤ (archAbsVal.map fun v => A * (⨆ j, v (w j)) ^ E).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun k => v.nonneg _) h_step_49274
      _ = _ := by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_pow,
          ← totalWeight, totalWeight_eq_finrank]
  have h2 : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ k, v.val (u k) ≤
      (∏ᶠ v : nonarchAbsVal (K := F), ⨆ j, v.val (w j)) ^ E := by
    rw [finprod_pow (i_sup_lem_10 hw0)]
    exact finprod_le_finprod₀ (i_sup_lem_10 hu) (fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      ((i_sup_lem_10 hw0).pow E) fun v =>
        Real.iSup_le (fun k => (hnon v.val v.2 k).trans (aux_sym_5406 v.val)) (pow_nonneg (hM _) E)
  have hu' : mulHeight u ≤ A ^ finrank ℚ F * mulHeight w ^ E := by
    rw [Height.mulHeight_eq hu, Height.mulHeight_eq hw0, mul_pow, ← mul_assoc]
    exact mul_le_mul h1 h2 (finprod_nonneg fun v => Real.iSup_nonneg fun k => v.val.nonneg _)
      (mul_nonneg (pow_nonneg h_step_37854.le _) (pow_nonneg (Multiset.prod_nonneg fun x hx => by
        obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx; exact hM v) _))
  calc logHeight u = Real.log (mulHeight u) := rfl
    _ ≤ Real.log (A ^ finrank ℚ F * mulHeight w ^ E) := Real.log_le_log (mulHeight_pos u) hu'
    _ = _ := by
      rw [Real.log_mul (pow_pos h_step_37854 _).ne' (pow_pos (mulHeight_pos w) E).ne', Real.log_pow, Real.log_pow]
      rfl

end aux_sym_5167.AuxNs409.AuxNs3282
