module
public import Proofs.MatrixLinear.Subspace2MatrixLinear718
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem fin_place_eq_lem_28 {m : ℕ} (y : Fin m → F) :
    (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace F => finiteNorm v (Fin.cons 1 y : Fin (m + 1) → F)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → F) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (witt_subspace_le_of_fin_place_lem_8 v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → F) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

theorem witt_subspace_le_of_inf_place_fin_place_lem_6 {m k : ℕ} (l : Fin m → F) (α : Fin k → F)
    (hI : ∀ w : InfinitePlace F,
      infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ≤ infiniteNorm w (Fin.cons 1 α : Fin (k + 1) → F))
    (hF : ∀ v : FinitePlace F,
      finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) ≤ finiteNorm v (Fin.cons 1 α : Fin (k + 1) → F)) :
    formHeight l ≤ formHeight α := by
  have hR : relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) ≤ relativeLogHeight (Fin.cons 1 α : Fin (k + 1) → F) := by
    unfold relativeLogHeight
    refine mul_le_mul ?_ ?_ ?_ ?_
    · exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (zero_le_one.trans (witt_subspace_le_of_inf_place_lem_8 w l)) _)
        (fun w _ => pow_le_pow_left₀ (zero_le_one.trans (witt_subspace_le_of_inf_place_lem_8 w l)) (hI w) _)
    · exact finprod_le_finprod₀ (fin_place_eq_lem_28 l)
        (fun v => zero_le_one.trans (witt_subspace_le_of_fin_place_lem_8 v l))
        (fin_place_eq_lem_28 α) hF
    · exact finprod_nonneg fun v => zero_le_one.trans (witt_subspace_le_of_fin_place_lem_8 v l)
    · exact Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (witt_subspace_le_of_inf_place_lem_8 w α)) _
  unfold formHeight affineHeight
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le (inf_place_prod_le_lem l)) hR) (Nat.cast_nonneg _)

theorem witt_subspace_prop_lem_272 (f : F → ℝ) (h1 : f 1 = 1) (hm : f (-1) ≤ 1) (h0 : f 0 ≤ 1)
    {n : ℕ} (α : Fin n → F) (i : Fin n) :
    ⨆ k : Fin (n + 1 + 1), f ((Fin.cons 1 (matrixLinearDef_718 α i.succ) : Fin (n + 1 + 1) → F) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) := by
  classical
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → F) k)).bddAbove
  have matrix_linear_le_lem_796 : 1 ≤ ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → F) k) :=
    le_ciSup_of_le hb 0 (by simp [h1])
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · simpa [h1] using matrix_linear_le_lem_796
  · refine Fin.cases ?_ (fun j => ?_) k'
    · exact le_ciSup_of_le hb i.succ (by simp [matrixLinearDef_718])
    · by_cases hj : j = i
      · subst hj
        simpa [matrixLinearDef_718] using hm.trans matrix_linear_le_lem_796
      · simpa [matrixLinearDef_718, Pi.single_apply, hj] using h0.trans matrix_linear_le_lem_796

theorem witt_subspace_le_lem_712 {G : Type*} [FunLike G F ℝ] [MonoidWithZeroHomClass G F ℝ]
    [NonnegHomClass G F ℝ] (g : G) : g (-1) ≤ 1 := by
  have h : g (-1) * g (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  nlinarith [apply_nonneg g (-1 : F)]

theorem witt_subspace_le_lem_846 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    formHeight (matrixLinearDef_718 α i.succ) ≤ formHeight α := by
  refine witt_subspace_le_of_inf_place_fin_place_lem_6 _ _ (fun w => ?_) (fun v => ?_)
  · exact witt_subspace_prop_lem_272 (fun y => w y) (by simp) (witt_subspace_le_lem_712 w) (by simp) α i
  · exact witt_subspace_prop_lem_272 (fun y => v y) (by simp) (witt_subspace_le_lem_712 v) (by simp) α i

theorem witt_subspace_le_lem_476 {n : ℕ} (α : Fin n → F) : listHeight (matrixLinearDef_718 α) ≤ formHeight α := by
  unfold listHeight
  refine ciSup_le fun r => ?_
  refine Fin.cases ?_ (fun i => ?_) r
  · have h0 : matrixLinearDef_718 α 0 = Pi.single 0 1 := by simp [matrixLinearDef_718]
    rw [h0, witt_subspace_eq_zero_lem_114]
    exact witt_subspace_le_lem_472 α
  · exact witt_subspace_le_lem_846 α i

theorem lin_indep_le_lem {n : ℕ} (α : Fin n → F) : discrLogAbsDef_8 (matrixLinearDef_718 α) ≤ discrLogAbsDef_12 α := by
  unfold discrLogAbsDef_8 discrLogAbsDef_12
  linarith [witt_subspace_le_lem_476 α]

theorem lin_indep_eq_lem_94 {n : ℕ} (α : Fin n → F) :
    LinearIndependent F (fun i => matrixLinearDef_718 α (id i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ r, c r * matrixLinearDef_718 α r k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [id, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hs : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have h := key j.succ
    rw [Fin.sum_univ_succ] at h
    simpa [matrixLinearDef_718, Pi.single_apply] using h
  have h0 : c 0 = 0 := by
    have h := key 0
    rw [Fin.sum_univ_succ] at h
    simpa [matrixLinearDef_718, hs] using h
  intro r
  exact Fin.cases h0 hs r

theorem witt_subspace_eq_of_sum_lem_36 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α 0 j) * (matrixLinearDef_984 σ α q j : ℂ) =
      (q : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp [matrixLinearDef_718, matrixLinearDef_984]

theorem witt_subspace_eq_of_sum_lem_6 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) (i : Fin n) :
    ∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α i.succ j) * (matrixLinearDef_984 σ α q j : ℂ) =
      (((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)) : ℝ) : ℂ) := by
  classical
  rw [Fin.sum_univ_succ]
  have hs : ∑ j : Fin n, (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α i.succ j.succ) *
      (matrixLinearDef_984 σ α q j.succ : ℂ) = -(round ((q : ℝ) * σ (α i)) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [matrixLinearDef_718, matrixLinearDef_984]
    · intro j _ hj
      simp [matrixLinearDef_718, Pi.single_apply, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hs]
  push_cast [matrixLinearDef_718, matrixLinearDef_984, Fin.cons_zero, Fin.cons_succ, RingHom.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem norm_abs_eq_of_sum_lem_2 (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (q : ℤ) :
    ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (matrixLinearDef_718 α (id i) j) *
        (matrixLinearDef_984 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, absDef_110 (q * σ (α i)) := by
  rw [Fin.prod_univ_succ]
  simp only [id]
  rw [witt_subspace_eq_of_sum_lem_36, Complex.norm_intCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [witt_subspace_eq_of_sum_lem_6, Complex.norm_real, Real.norm_eq_abs, absDef_110]

theorem witt_subspace_eq_lem_2024 : LinIndepNormAbsStruct := fun _ _ _ _ α σ q =>
  ⟨lin_indep_eq_lem_94 α, lin_indep_le_lem α, norm_abs_eq_of_sum_lem_2 σ α q⟩

end Arithmetic2.Roth.Subspace2
