module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3
public import Proofs.NumberField.NumberFieldPlaceLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_15 (w : InfinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ placeISupDef_2 w (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold placeISupDef_2
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem le_of_place_lem_13 (v : FinitePlace F) {m : ℕ} (l : Fin m → F) :
    1 ≤ placeISupDef v (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold placeISupDef
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
  simp

theorem aux_le_lem_1062 {m : ℕ} (l : Fin m → F) : 1 ≤ auxDef_2074 (Fin.cons 1 l : Fin (m + 1) → F) := by
  unfold auxDef_2074
  have h1 : 1 ≤ ∏ w : InfinitePlace F, placeISupDef_2 w (Fin.cons 1 l : Fin (m + 1) → F) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_of_place_lem_15 w l)
  have h2 : 1 ≤ ∏ᶠ v : FinitePlace F, placeISupDef v (Fin.cons 1 l : Fin (m + 1) → F) :=
    finprod_induction (fun y : ℝ => 1 ≤ y) le_rfl
      (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) (fun v => le_of_place_lem_13 v l)
  exact one_le_mul_of_one_le_of_one_le h1 h2

theorem eq_of_place_lem_17 (w : InfinitePlace F) {m : ℕ} (j : Fin m) :
    placeISupDef_2 w (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (le_of_place_lem_15 w _)
  unfold placeISupDef_2
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem eq_of_place_lem_48 (v : FinitePlace F) {m : ℕ} (j : Fin m) :
    placeISupDef v (Fin.cons 1 (Pi.single j 1) : Fin (m + 1) → F) = 1 := by
  refine le_antisymm ?_ (le_of_place_lem_13 v _)
  unfold placeISupDef
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem aux_lem_13828 {m : ℕ} (j : Fin m) : aux_sym_9179 (Pi.single j 1 : Fin m → F) = 0 := by
  unfold aux_sym_9179 aux_decl_372 auxDef_2074
  simp [eq_of_place_lem_17, eq_of_place_lem_48]

theorem aux_eq_lem_3355 {n : ℕ} (α : Fin n → F) : aux_sym_2782 (auxDef_6719 α) = aux_sym_9179 α := by
  unfold aux_sym_2782
  refine le_antisymm (ciSup_le fun r => ?_)
    (le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [auxDef_6719]))
  refine Fin.cases ?_ (fun j => ?_) r
  · simp [auxDef_6719]
  · simp only [auxDef_6719, Fin.cons_succ]
    rw [aux_lem_13828]
    exact aux_le_lem_3861 α

theorem aux_eq_lem_3963 {n : ℕ} (α : Fin n → F) : aux_sym_7731 (auxDef_6719 α) = logDef_125 α := by
  unfold aux_sym_7731 logDef_125
  rw [aux_eq_lem_3355]

theorem aux_eq_lem_14265 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) :
    auxDef_6719 α (auxDef_12819 i₀ i₀) = α := by
  simp [auxDef_6719, auxDef_12819]

theorem aux_eq_lem_7959 {n : ℕ} (α : Fin n → F) {i₀ i : Fin n} (h : i ≠ i₀) :
    auxDef_6719 α (auxDef_12819 i₀ i) = Pi.single i 1 := by
  simp [auxDef_6719, auxDef_12819, h]

theorem lin_indep_lem_29 {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (h : α i₀ ≠ 0) :
    LinearIndependent F (fun i => auxDef_6719 α (auxDef_12819 i₀ i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k, ∑ i, c i * auxDef_6719 α (auxDef_12819 i₀ i) k = 0 := by
    intro k
    have hk := congrFun hc k
    rw [Finset.sum_apply] at hk
    simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hk
  have hc0 : c i₀ = 0 := by
    have h1 := key i₀
    have hs : ∑ i, c i * auxDef_6719 α (auxDef_12819 i₀ i) i₀ = c i₀ * α i₀ := by
      rw [Finset.sum_eq_single i₀, aux_eq_lem_14265]
      · intro i _ hi
        rw [aux_eq_lem_7959 α hi, Pi.single_apply, if_neg (Ne.symm hi), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i₀) hn
    rw [hs] at h1
    exact (mul_eq_zero.mp h1).resolve_right h
  intro i
  by_cases hi : i = i₀
  · rw [hi]; exact hc0
  · have h1 := key i
    have hs : ∑ k, c k * auxDef_6719 α (auxDef_12819 i₀ k) i = c i := by
      rw [Finset.sum_eq_single i, aux_eq_lem_7959 α hi, Pi.single_apply, if_pos rfl,
        mul_one]
      · intro k _ hk
        by_cases aux_sym_6142 : k = i₀
        · rw [aux_sym_6142, hc0, zero_mul]
        · rw [aux_eq_lem_7959 α aux_sym_6142, Pi.single_apply, if_neg (Ne.symm hk), mul_zero]
      · intro hn; exact absurd (Finset.mem_univ i) hn
    rw [hs] at h1
    exact h1

theorem complex_sum_eq_of_ring_hom_lem (σ : F →+* ℂ) {n : ℕ} (i : Fin n) (x : Fin n → ℤ) :
    ∑ j, σ ((Pi.single i 1 : Fin n → F) j) * (x j : ℂ) = x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_apply, if_neg hj, map_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_univ i) hn

theorem aux_le_lem_745 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ aux_sym_7327 x := by
  unfold aux_sym_7327
  exact le_ciSup (Set.finite_range fun k => |(x k : ℝ)|).bddAbove i

theorem complex_norm_le_of_ring_hom_lem {n : ℕ} (α : Fin n → F) (i₀ : Fin n) (σ : F →+* ℂ) (x : Fin n → ℤ) :
    ∏ i : Fin n, ‖∑ j : Fin n, σ (auxDef_6719 α (auxDef_12819 i₀ i) j) * (x j : ℂ)‖ ≤
      ‖∑ j, σ (α j) * (x j : ℂ)‖ * aux_sym_7327 x ^ (n - 1) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [aux_eq_lem_14265]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ Finset.univ.erase i₀, ‖∑ j : Fin n, σ (auxDef_6719 α (auxDef_12819 i₀ i) j) * (x j : ℂ)‖
      ≤ ∏ _i ∈ Finset.univ.erase i₀, aux_sym_7327 x := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => ?_)
        rw [aux_eq_lem_7959 α (Finset.ne_of_mem_erase hi), complex_sum_eq_of_ring_hom_lem,
          Complex.norm_intCast]
        exact aux_le_lem_745 x i
    _ = aux_sym_7327 x ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

theorem aux_lem_9650 : numberFieldLinIndepRingHomDef_2 := fun _ _ _ _ α i₀ h =>
  ⟨lin_indep_lem_29 α i₀ h, aux_eq_lem_3963 α, fun σ x => complex_norm_le_of_ring_hom_lem α i₀ σ x⟩

end aux_sym_5167.AuxNs191.AuxNs380
