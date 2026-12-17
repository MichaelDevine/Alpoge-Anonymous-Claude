module
public import Proofs.NumberField.NumberFieldFinrankLinIndep2
public import Proofs.NumberField.NumberFieldPlaceLinIndepLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem finrank_exp_eq_lem_3 {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) = auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (aux_le_lem_1062 α)
  have hh : (Module.finrank ℚ F : ℝ) * aux_sym_9179 α = Real.log (auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [aux_sym_9179, aux_decl_372]
    field_simp
  rw [hh, Real.exp_log hR]

theorem le_of_ring_hom_lem_8 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ placeISupDef_2 w₀ x := by
    unfold placeISupDef_2
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : placeISupDef_2 w₀ x ≤ placeISupDef_2 w₀ x ^ w₀.mult :=
    le_self_pow₀ (le_of_place_lem_15 w₀ α) InfinitePlace.mult_ne_zero
  have h3 : placeISupDef_2 w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, placeISupDef_2 w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => placeISupDef_2 w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (le_of_place_lem_15 w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_of_place_lem_15 w α))
  have h4 : ∏ w : InfinitePlace F, placeISupDef_2 w x ^ w.mult ≤ auxDef_2074 x := by
    unfold auxDef_2074
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (le_of_place_lem_15 w α)) _)
      (one_le_finprod fun v => le_of_place_lem_13 v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))

theorem aux_le_lem_4875 (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith

theorem aux_lem_9979 : numberFieldFinrankRingHomDef_12 := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) = auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F) :=
    finrank_exp_eq_lem_3 α
  have aux_sym_4735 : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) := by
    rw [hE]; exact aux_le_lem_1062 α
  have aux_sym_1386 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold aux_sym_7327
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [ringHomDef_106, Fin.cons_zero]
    nlinarith
  · simp only [ringHomDef_106, Fin.cons_succ]
    have h1 := aux_le_lem_4875 ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) := by
      rw [hE]; exact le_of_ring_hom_lem_8 σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith

end aux_sym_5167.AuxNs191.AuxNs380
