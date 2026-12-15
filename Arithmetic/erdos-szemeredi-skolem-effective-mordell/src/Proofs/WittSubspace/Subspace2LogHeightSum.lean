module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34
public import Proofs.AbelianHeights.Subspace2LogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

open NumberField

private theorem log_height_sum_le_lem_16 {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  classical
  set z : (a : Fin n) → Fin 2 → K := fun a => ![x a, 1]
  have h_step_hyp_21172 : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h 1
    simp [z] at this
  have h_exists_hyp_210 := Height.mulHeight_fun_prod_eq h_step_hyp_21172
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
      _ = ∏ a, Height.mulHeight (z a) := h_exists_hyp_210
      _ = ∏ a, Height.mulHeight₁ (x a) := by simp [z, Height.mulHeight₁_eq_mulHeight]
  rw [Height.logHeight_eq_log_mulHeight]
  simp_rw [Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ => Height.mulHeight₁_ne_zero _)]
  exact Real.log_le_log (Height.mulHeight_pos _) hle

private theorem witt_subspace_ne_zero_lem_148 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem witt_subspace_le_lem_472 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ formHeight x := by
  unfold formHeight
  rw [abelian_heights_eq_lem_248.2 K _ _ (witt_subspace_ne_zero_lem_148 x)]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem witt_subspace_eq_zero_lem_116 {K : Type} [Field K] [NumberField K] {n : ℕ} :
    affineHeight (0 : Fin n → K) = 0 := by
  have hinf : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by
    simp [infiniteNorm, Real.iSup_const_zero]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) ^ w.mult = 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hinf w]; exact zero_pow w.mult_ne_zero)
  simp [affineHeight, relativeLogHeight, mvpoly_poly_tot_deg_le_lem_206]

theorem log_height_abs_eq_lem : SumStruct92 := by
  intro K _ _ n x
  constructor
  · unfold formHeight
    rw [abelian_heights_eq_lem_248.2 K _ _ (witt_subspace_ne_zero_lem_148 x)]
    simp_rw [abelian_heights_eq_lem_248.1 K]
    rw [← Finset.sum_div]
    gcongr
    refine (log_height_sum_le_lem_16 _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [Height.logHeight₁_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [witt_subspace_eq_zero_lem_116]
      exact witt_subspace_le_lem_472 _
    · unfold formHeight
      rw [abelian_heights_eq_lem_248.2 K _ _ hx, abelian_heights_eq_lem_248.2 K _ _ (witt_subspace_ne_zero_lem_148 x)]
      gcongr
      have hcomp : x = (Fin.cons 1 x : Fin (n + 1) → K) ∘ Fin.succ := by
        funext i
        simp
      conv_lhs => rw [hcomp]
      exact Height.logHeight_comp_le _ _

end Arithmetic2.Roth.Subspace2
