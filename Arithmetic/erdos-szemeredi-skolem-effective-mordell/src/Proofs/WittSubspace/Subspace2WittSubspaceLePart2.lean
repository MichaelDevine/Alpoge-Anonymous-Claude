module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_le_of_inf_place_lem_8 (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold infiniteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem witt_subspace_le_of_fin_place_lem_8 (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold finiteNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem inf_place_prod_le_lem {m : ℕ} (l : Fin m → F) : 1 ≤ relativeLogHeight (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold relativeLogHeight
  have h1 : 1 ≤ ∏ w : InfinitePlace F, infiniteNorm w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (witt_subspace_le_of_inf_place_lem_8 w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => witt_subspace_le_of_fin_place_lem_8 v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem witt_subspace_eq_of_inf_place_lem_6 (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    infiniteNorm w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (witt_subspace_le_of_inf_place_lem_8 w _)
  unfold infiniteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem witt_subspace_eq_of_fin_place_lem_38 (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    finiteNorm v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (witt_subspace_le_of_fin_place_lem_8 v _)
  unfold finiteNorm
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem witt_subspace_eq_zero_lem_114 {m : ℕ} (j : Fin m) : formHeight (Pi.single j 1 : Fin m → F) = 0 := by
  unfold formHeight affineHeight relativeLogHeight
  simp [witt_subspace_eq_of_inf_place_lem_6, witt_subspace_eq_of_fin_place_lem_38]

theorem witt_subspace_eq_lem_674 {n : ℕ} (α : Fin n → F) : listHeight (matrixLinearDef_740 α) = formHeight α := by
  unfold listHeight
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [matrixLinearDef_740]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [matrixLinearDef_740]
  · simp only [matrixLinearDef_740, Fin.cons_succ]
    rw [witt_subspace_eq_zero_lem_114]
    exact witt_subspace_le_lem_472 α

theorem witt_subspace_eq_lem_832 {n : ℕ} (α : Fin n → F) : discrLogAbsDef_8 (matrixLinearDef_740 α) = discrLogAbsDef_12 α := by
  unfold discrLogAbsDef_8 discrLogAbsDef_12
  rw [witt_subspace_eq_lem_674]

theorem witt_subspace_eq_lem_3062 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i₀) = α := by
  simp [matrixLinearDef_740, matrixLinearDef_1462]

theorem witt_subspace_eq_lem_1718 {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) = Pi.single i 1 := by
  simp [matrixLinearDef_740, matrixLinearDef_1462, h]

theorem lin_indep_eq_lem_30 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, witt_subspace_eq_lem_3062]
      · intro i _ hi
        rw [witt_subspace_eq_lem_1718 α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * matrixLinearDef_740 α (matrixLinearDef_1462 i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, witt_subspace_eq_lem_1718 α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases core_arithmetic_exists_lem_758 : k = i₀
        · rw [core_arithmetic_exists_lem_758, hc0, zero_mul]
        · rw [witt_subspace_eq_lem_1718 α core_arithmetic_exists_lem_758, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem sum_eq_lem_1830 (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem norm_abs_sum_le_lem {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ absDef_380 x := by
  unfold absDef_380
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem norm_sum_le_lem_108 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * absDef_380 x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [witt_subspace_eq_lem_3062]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, absDef_380 x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [witt_subspace_eq_lem_1718 α (Finset.ne_of_mem_erase hi), sum_eq_lem_1830,
          Complex.norm_intCast]
        exact norm_abs_sum_le_lem x i
    _ = absDef_380 x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem witt_subspace_eq_lem_1012 : LinIndepNormSumStruct := fun _ _ _ _ α i₀ h =>
  ⟨lin_indep_eq_lem_30 α i₀ h, witt_subspace_eq_lem_832 α, fun σ x => norm_sum_le_lem_108 α i₀ σ x⟩

end Arithmetic2.Roth.Subspace2
