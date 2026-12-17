module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57
public import Proofs.NumberField.NumberFieldFinrankEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

open NumberField

private theorem sum_le_lem_110 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  classical
  set z : (a : Fin n) → Fin 2 → K := fun a => ![x a, 1]
  have h_step_18726 : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h 1
    simp [z] at this
  have h_step_24489 := Height.mulHeight_fun_prod_eq h_step_18726
  set g : Fin n → ((a : Fin n) → Fin 2) := fun i a => if a = i then 0 else 1
  have hx : x = (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) ∘ g := by
    funext i
    simp only [Function.comp, g, z]
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hle : Height.mulHeight x ≤ ∏ a, Height.mulHeight₁ (x a) := by
    calc Height.mulHeight x
        ≤ Height.mulHeight (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) := by
          conv_lhs => rw [hx]
          exact Height.mulHeight_comp_le _ _
      _ = ∏ a, Height.mulHeight (z a) := h_step_24489
      _ = ∏ a, Height.mulHeight₁ (x a) := by simp [z, Height.mulHeight₁_eq_mulHeight]
  rw [Height.logHeight_eq_log_mulHeight]
  simp_rw [Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ => Height.mulHeight₁_ne_zero _)]
  exact Real.log_le_log (Height.mulHeight_pos _) hle

private theorem aux_ne_zero_lem_586 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem aux_le_lem_3861 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ aux_sym_9179 x := by
  unfold aux_sym_9179
  rw [aux_lem_2895.2 K _ _ (aux_ne_zero_lem_586 x)]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem aux_eq_zero_lem_924 {K : Type} [Field K] [NumberField K] {n : ℕ} :
    aux_decl_372 (0 : Fin n → K) = 0 := by
  have hinf : ∀ w : InfinitePlace K, placeISupDef_2 w (0 : Fin n → K) = 0 := fun w => by
    simp [placeISupDef_2, Real.iSup_const_zero]
  have aux_sym_8200 : ∏ w : InfinitePlace K, placeISupDef_2 w (0 : Fin n → K) ^ w.mult = 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hinf w]; exact zero_pow w.mult_ne_zero)
  simp [aux_decl_372, auxDef_2074, aux_sym_8200]

theorem aux_lem_7022 : numberFieldSumDef_7 := by
  intro K _ _ n x
  constructor
  · unfold aux_sym_9179
    rw [aux_lem_2895.2 K _ _ (aux_ne_zero_lem_586 x)]
    simp_rw [aux_lem_2895.1 K]
    rw [← Finset.sum_div]
    gcongr
    refine (sum_le_lem_110 _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [Height.logHeight₁_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [aux_eq_zero_lem_924]
      exact aux_le_lem_3861 _
    · unfold aux_sym_9179
      rw [aux_lem_2895.2 K _ _ hx, aux_lem_2895.2 K _ _ (aux_ne_zero_lem_586 x)]
      gcongr
      have hcomp : x = (Fin.cons 1 x : Fin (n + 1) → K) ∘ Fin.succ := by
        funext i
        simp
      conv_lhs => rw [hcomp]
      exact Height.logHeight_comp_le _ _

end aux_sym_5167.AuxNs191.AuxNs380
