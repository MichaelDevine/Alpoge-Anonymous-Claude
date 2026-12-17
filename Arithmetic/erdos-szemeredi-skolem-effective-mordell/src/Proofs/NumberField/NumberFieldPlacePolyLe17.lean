module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Polynomial

private theorem aux_sym_5174 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem log_le_of_number_field_place_lem_2 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : aux_sym_9179 x ≤ Real.log B := by
  classical
  unfold aux_sym_9179 aux_decl_372
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have h_step_10082 : ∀ v : FinitePlace K, placeISupDef v y = 1 := by
    intro v
    unfold placeISupDef
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have h_step_49938 : ∀ w : InfinitePlace K, 1 ≤ placeISupDef_2 w y ∧ placeISupDef_2 w y ≤ B := by
    intro w
    unfold placeISupDef_2
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, placeISupDef v y) = 1 := by
    simp only [h_step_10082, finprod_one]
  have hrel : auxDef_2074 y ≤ B ^ Module.finrank ℚ K := by
    unfold auxDef_2074
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ placeISupDef_2 w y := fun w => by linarith [(h_step_49938 w).1]
    gcongr with w hw <;>
      first | exact (h_step_49938 w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have h_step_10573 : 0 < auxDef_2074 y := by
    unfold auxDef_2074
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(h_step_49938 w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (auxDef_2074 y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log h_step_10573 hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem aux_lem_9652 : numberFieldLogDef_8 := by
  intro K _ _ n R x hR hx
  refine log_le_of_number_field_place_lem_2 x (fun v i => aux_sym_5174 v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding

end aux_sym_5167.AuxNs191.AuxNs380
