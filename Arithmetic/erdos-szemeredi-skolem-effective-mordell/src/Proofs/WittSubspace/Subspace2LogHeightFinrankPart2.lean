module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem log_height_finrank_eq_lem_14 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem log_height_finrank_eq_lem_38 {n : ℕ} (l : Fin n → K) :
    formHeight l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  log_height_finrank_eq_lem_14 _ fun h => one_ne_zero (congrFun h 0)

private theorem witt_subspace_le_lem_472 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l := by
  rw [log_height_finrank_eq_lem_38]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem witt_subspace_eq_zero_lem_114 (t : K) :
    formHeight ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [log_height_finrank_eq_lem_38, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem witt_subspace_le_lem_372 {m : ℕ} (x : Fin m → K) (i : Fin m) :
    formHeight ![x i] ≤ formHeight x := by
  rw [log_height_finrank_eq_lem_38, log_height_finrank_eq_lem_38]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem sum_le_lem_170 {m : ℕ} (t : Fin m → K) : formHeight t ≤ ∑ i, formHeight ![t i] := by
  simp only [log_height_finrank_eq_lem_38]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem discr_abs_le_lem_22 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_le_of_fin_place_lem_16 (T : Finset (FinitePlace K)) : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := by
  unfold finPlaceIdealNormIdealDef_4
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem witt_subspace_eq_lem_3282 (A : ℕ → ℕ → ℕ) : IsWittSubspaceEqPred584 A := by
  intro hA K _ _ d hd T r a x I j₀ prop_fld_236 hx₀ hunit artin_galois_exists_of_submodule_matrix_lem j hj
  obtain ⟨-, coeff_ne_zero_of_val_lem, hsum, hsub⟩ := artin_galois_exists_of_submodule_matrix_lem
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (coeff_ne_zero_of_val_lem j₀ prop_fld_236)
  have val_fld_5668 : 0 ≤ Real.log |(discr K : ℝ)| := discr_abs_le_lem_22
  have hL2 : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := log_le_of_fin_place_lem_16 T
  have hS : 0 ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => witt_subspace_le_lem_472 _
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases h_step_hyp_38906 : j = j₀
  · subst h_step_hyp_38906
    rw [hx₀, witt_subspace_eq_zero_lem_114, Height.logHeight₁_one, zero_div]
    exact mul_nonneg h_ne_zero_hyp_1368 (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨h_step_hyp_38906, hj⟩
  set m := I.card - 1
  have abs_eq_lem_1044 : (I.erase j₀).card = m := Finset.card_erase_of_mem prop_fld_236
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq abs_eq_lem_1044).symm
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have h_eq_hyp_4464 : ∀ i, IsFinPlaceFinPlaceNeZeroPred T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have h_step_hyp_35432 : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) prop_fld_236
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          core_arithmetic_eq_of_has_deriv_lem_2 fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [h_step_hyp_35432, neg_neg, div_self ha₀]
  have h_eq_hyp_8556 : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J matrix_eq_zero_lem_168
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have h_subset_hyp_82 : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (h_subset_hyp_82.trans_ssubset (Finset.erase_ssubset prop_fld_236)) (matrix_eq_zero_lem_168.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' h_eq_hyp_4464 heq h_eq_hyp_8556
  have ha' : formHeight a' ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] := by
    calc formHeight a' ≤ ∑ i, formHeight ![a' i] := sum_le_lem_170 a'
      _ = ∑ i, formHeight ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', witt_subspace_eq_zero_lem_114, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, formHeight ![a j / a j₀] := core_arithmetic_eq_of_has_deriv_lem_2 fun j => formHeight ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, formHeight ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => witt_subspace_le_lem_472 _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc formHeight ![x j] ≤ formHeight x' := hxj ▸ witt_subspace_le_lem_372 x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + formHeight a' + Real.log |(discr K : ℝ)| + Real.log (finPlaceIdealNormIdealDef_4 T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_1368

end Arithmetic2.Roth.Subspace2
