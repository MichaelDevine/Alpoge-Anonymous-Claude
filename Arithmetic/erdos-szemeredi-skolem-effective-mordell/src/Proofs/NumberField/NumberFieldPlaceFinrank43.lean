module
public import Proofs.NumberField.NumberFieldPolyFinrank17
public import Proofs.NumberField.NumberFieldPlaceLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_2701 : numberFieldFinrankRingHomDef_8 := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ auxDef_2074 x := aux_le_lem_5393 x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 ![α]) = auxDef_2074 x := by
    unfold aux_sym_9179 aux_decl_372
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ placeISupDef_2 w x := fun w => by
    unfold placeISupDef_2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ placeISupDef v x := fun v => by
    unfold placeISupDef
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ placeISupDef_2 w x := by
    unfold placeISupDef_2
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have aux_sym_5406 : placeISupDef_2 w x ≤ placeISupDef_2 w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have h_step_12352 : 1 ≤ ∏ w' ∈ Finset.univ.erase w, placeISupDef_2 w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have aux_sym_8200 : placeISupDef_2 w x ^ w.mult ≤ ∏ w' : InfinitePlace F, placeISupDef_2 w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans aux_sym_5406)) h_step_12352
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, placeISupDef v x := one_le_finprod hF
  unfold auxDef_2074
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, placeISupDef_2 w' x ^ w'.mult := hw.trans (aux_sym_5406.trans aux_sym_8200)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end aux_sym_5167.AuxNs191.AuxNs380
