module
public import Proofs.CoreArithmetic.Subspace2Poly136
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem witt_subspace_eq_lem_264 : FinrankExpNormStruct := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ relativeLogHeight x := witt_subspace_le_lem_674 x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight ![α]) = relativeLogHeight x := by
    unfold formHeight affineHeight
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infiniteNorm w x := fun w => by
    unfold infiniteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finiteNorm v x := fun v => by
    unfold finiteNorm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infiniteNorm w x := by
    unfold infiniteNorm
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have deriv_coeff_nat_deg_le_lem_6 : infiniteNorm w x ≤ infiniteNorm w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have h_prod_mem_hyp_4 : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infiniteNorm w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have mvpoly_poly_tot_deg_le_lem_206 : infiniteNorm w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans deriv_coeff_nat_deg_le_lem_6)) h_prod_mem_hyp_4
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v x := one_le_finprod hF
  unfold relativeLogHeight
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infiniteNorm w' x ^ w'.mult := hw.trans (deriv_coeff_nat_deg_le_lem_6.trans mvpoly_poly_tot_deg_le_lem_206)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end Arithmetic2.Roth.Subspace2
