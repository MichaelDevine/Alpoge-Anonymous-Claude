module
public import Proofs.WittSubspace.Subspace2Poly118
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart13
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart2
public import Proofs.CoreArithmetic.Subspace2CoreArithmetic1812
public import Proofs.WittSubspace.Subspace2WittSubspaceEqPart6

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Height

variable {K : Type} [Field K] [NumberField K]

private theorem witt_subspace_eq_lem_2532 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

private theorem log_height_finrank_eq_lem_14 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, witt_subspace_eq_lem_2532 hx, logHeight_eq_log_mulHeight]

private theorem log_height_finrank_eq_lem_52 (a : K) :
    formHeight ![a] = logHeight₁ a / (Module.finrank ℚ K : ℝ) := by
  have coeff_ne_zero_of_val_lem : (![1, a] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  change affineHeight ![1, a] = _
  rw [log_height_finrank_eq_lem_14 coeff_ne_zero_of_val_lem, logHeight₁_eq_logHeight, logHeight_swap]

private theorem fin_place_log_height_le_of_sum_lem_2 (x : K) :
    ∑ᶠ v : FinitePlace K, Real.posLog (v x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private theorem witt_subspace_eq_zero_lem_116 {n : ℕ} : affineHeight (0 : Fin n → K) = 0 := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (0 : Fin n → K) = 0 := fun w => by
    unfold infiniteNorm
    simp [Real.iSup_const_zero]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : relativeLogHeight (0 : Fin n → K) = 0 := by
    unfold relativeLogHeight
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hI w]; exact zero_pow InfinitePlace.mult_ne_zero),
      zero_mul]
  rw [affineHeight, h0, Real.log_zero, zero_div]

private theorem log_height_finrank_le_lem_10 {n : ℕ} (x : Fin n → K) :
    affineHeight x ≤ logHeight x / (Module.finrank ℚ K : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, witt_subspace_eq_zero_lem_116]
    exact div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  · exact (log_height_finrank_eq_lem_14 hx).le

private theorem log_height_le_lem_102 {m : ℕ} (l : Fin m) (a : K) :
    logHeight (Pi.mulSingle l a : Fin m → K) ≤ logHeight₁ a := by
  have h : (Pi.mulSingle l a : Fin m → K) = ![a, 1] ∘ fun j => if j = l then 0 else 1 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.mulSingle_apply, hj]
  rw [h, logHeight₁_eq_logHeight]
  exact logHeight_comp_le _ _

private theorem log_height_sum_prod_le_lem_6 {m : ℕ} (s : Finset (Fin m)) (f : Fin m → Fin m → K) :
    logHeight (∏ l ∈ s, f l) ≤ ∑ l ∈ s, logHeight (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (logHeight_mul_le _ _).trans (by linarith)

private theorem witt_subspace_le_of_poly_lem_2 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ coeffSumPolyDef e α P := by
  unfold coeffSumPolyDef
  have h1 := witt_subspace_le_lem_472 (K := K) α
  have h2 : 0 ≤ ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => witt_subspace_le_lem_472 _
  linarith

private theorem witt_subspace_le_of_poly_lem {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    formHeight α ≤ polyDef_74 e α P k := by
  unfold polyDef_74 coeffSumPolyDef
  have h1 : 0 ≤ ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) :=
    Finset.sum_nonneg fun i _ => witt_subspace_le_lem_472 _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h2 : 0 ≤ (e : ℝ) * Real.log ((k : ℝ) + 1) := mul_nonneg he (Real.log_nonneg (by linarith))
  have h3 : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

private theorem witt_subspace_le_of_poly_lem_10 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    0 ≤ polyDef_74 e α P k :=
  (witt_subspace_le_lem_472 α).trans (witt_subspace_le_of_poly_lem α P k)

private theorem discr_log_le_of_poly_lem {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K) (k : ℕ) :
    polyDef_74 e α P k ≤
      (1 + e) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1) := by
  have h0 := witt_subspace_le_of_poly_lem_2 (e := e) α P
  have hdisc := discr_abs_le_lem_22 (K := K)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have he : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity)
    linarith
  have hm : 0 ≤ (e : ℝ) * (coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) := mul_nonneg he0 (by linarith)
  unfold polyDef_74
  nlinarith

private theorem witt_subspace_le_of_poly_nat_deg_lem {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (k : ℕ) (i : Fin n) :
    formHeight ![(P i).eval (k : K)] ≤ polyDef_74 e α P k := by
  have h := core_arithmetic_eq_lem_19554 K e (P i) (hP i) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [Nat.abs_cast] at h
  have hc : formHeight (fun j : Fin (e + 1) => (P i).coeff j) ≤ coeffSumPolyDef e α P := by
    unfold coeffSumPolyDef
    have h1 := witt_subspace_le_lem_472 (K := K) α
    have h2 : formHeight (fun j : Fin (e + 1) => (P i).coeff j) ≤
        ∑ i', formHeight (fun j : Fin (e + 1) => (P i').coeff j) :=
      Finset.single_le_sum (f := fun i' => formHeight (fun j : Fin (e + 1) => (P i').coeff j))
        (fun i' _ => witt_subspace_le_lem_472 _) (Finset.mem_univ i)
    linarith
  unfold polyDef_74
  linarith

private theorem finrank_le_lem_220 {artinGaloisDef_1328 : ℕ → ℕ} (hL : FinrankStruct6 artinGaloisDef_1328) {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → K} (hα : IsWittSubspaceNeZeroPred44 α) :
    1 ≤ (artinGaloisDef_1328 (Module.finrank ℚ K) : ℝ) * affineHeight α := by
  have coeff_ne_zero_of_val_lem : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h1 := hL K _ rfl (α ⟨0, by omega⟩ / α ⟨1, by omega⟩) (div_ne_zero (hα.1 _) (hα.1 _))
    (hα.2 _ _ coeff_ne_zero_of_val_lem)
  have h2 := (witt_subspace_eq_lem_386 K).2.2.2.1 n α ⟨0, by omega⟩ ⟨1, by omega⟩ (hα.1 _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

private theorem witt_subspace_le_of_poly_nat_deg_lem_2 {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hP : ∀ i, (P i).natDegree ≤ e) (hα0 : α ≠ 0) (k m : ℕ) (ι : Fin m → Fin n) :
    affineHeight (polyDef_118 α P ι k) ≤ k * affineHeight α + m * polyDef_74 e α P k := by
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hy : polyDef_118 α P ι k = (fun l => (P (ι l)).eval (k : K)) * (α ∘ ι) ^ k := by
    funext l
    simp [polyDef_118]
  have h1 : logHeight (polyDef_118 α P ι k) ≤
      logHeight (fun l => (P (ι l)).eval (k : K)) + k * logHeight α := by
    rw [hy]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_pow]
    have := logHeight_comp_le ι α
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have h3 : ∀ l, logHeight₁ ((P (ι l)).eval (k : K)) ≤
      (Module.finrank ℚ K : ℝ) * polyDef_74 e α P k := fun l => by
    have h := witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l)
    rw [log_height_finrank_eq_lem_52, div_le_iff₀ hD] at h
    linarith
  have h2 : logHeight (fun l => (P (ι l)).eval (k : K)) ≤
      m * ((Module.finrank ℚ K : ℝ) * polyDef_74 e α P k) := by
    calc logHeight (fun l => (P (ι l)).eval (k : K))
        = logHeight (∏ l, Pi.mulSingle l ((P (ι l)).eval (k : K))) := by
          rw [Finset.univ_prod_mulSingle]
      _ ≤ ∑ l, logHeight (Pi.mulSingle l ((P (ι l)).eval (k : K)) : Fin m → K) :=
          log_height_sum_prod_le_lem_6 _ _
      _ ≤ ∑ l, logHeight₁ ((P (ι l)).eval (k : K)) :=
          Finset.sum_le_sum fun l _ => log_height_le_lem_102 l _
      _ ≤ ∑ _l : Fin m, (Module.finrank ℚ K : ℝ) * polyDef_74 e α P k :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = m * ((Module.finrank ℚ K : ℝ) * polyDef_74 e α P k) := by simp
  have h5 := log_height_finrank_le_lem_10 (polyDef_118 α P ι k)
  have core_arithmetic_eq_lem_23628 : logHeight (polyDef_118 α P ι k) / (Module.finrank ℚ K : ℝ) ≤
      k * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polyDef_74 e α P k := by
    rw [div_le_iff₀ hD]
    have e1 : ((k : ℝ) * (logHeight α / (Module.finrank ℚ K : ℝ)) + m * polyDef_74 e α P k) *
        (Module.finrank ℚ K : ℝ) =
        k * logHeight α + m * ((Module.finrank ℚ K : ℝ) * polyDef_74 e α P k) := by
      rw [add_mul, mul_assoc (k : ℝ), div_mul_cancel₀ _ hD.ne']
      ring
    rw [e1]
    linarith
  rw [log_height_finrank_eq_lem_14 hα0]
  linarith

private theorem finrank_le_of_poly_inj_lem {artinGaloisDef_1328 : ℕ → ℕ} (hL : FinrankStruct6 artinGaloisDef_1328) {n e : ℕ} {α : Fin n → K}
    {P : Fin n → Polynomial K} (hα : IsWittSubspaceNeZeroPred44 α) (hP : ∀ i, (P i).natDegree ≤ e)
    {k m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) (hm : 2 ≤ m) :
    (k : ℝ) ≤ artinGaloisDef_1328 (Module.finrank ℚ K) * (affineHeight (polyDef_118 α P ι k) + 2 * polyDef_74 e α P k) := by
  have hH := witt_subspace_eq_lem_386 K
  obtain ⟨l₀, l₁, hl⟩ : ∃ l₀ l₁ : Fin m, l₀ ≠ l₁ := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have coeff_ne_zero_of_val_lem : ι l₀ ≠ ι l₁ := fun h => hl (hι h)
  have ha₀ := hα.1 (ι l₀)
  have ha₁ := hα.1 (ι l₁)
  have hz₀ := hz l₀
  have hz₁ := hz l₁
  have hγ := hL K _ rfl (α (ι l₀) / α (ι l₁)) (div_ne_zero ha₀ ha₁) (hα.2 _ _ coeff_ne_zero_of_val_lem)
  have deriv_coeff_nat_deg_le_lem_6 : formHeight ![(α (ι l₀) / α (ι l₁)) ^ k] = k * formHeight ![α (ι l₀) / α (ι l₁)] := by
    rw [log_height_finrank_eq_lem_52, log_height_finrank_eq_lem_52, logHeight₁_pow, mul_div_assoc]
  have hy₁ : polyDef_118 α P ι k l₁ ≠ 0 := mul_ne_zero hz₁ (pow_ne_zero _ ha₁)
  have heq : (α (ι l₀) / α (ι l₁)) ^ k = (polyDef_118 α P ι k l₀ / polyDef_118 α P ι k l₁) *
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)) := by
    simp only [polyDef_118]
    rw [div_pow]
    field_simp
  have log_height_le_lem_26 : formHeight ![(P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K)] ≤
      formHeight ![(P (ι l₁)).eval (k : K)] + formHeight ![(P (ι l₀)).eval (k : K)] := by
    have hinv : formHeight ![((P (ι l₀)).eval (k : K))⁻¹] = formHeight ![(P (ι l₀)).eval (k : K)] := by
      rw [log_height_finrank_eq_lem_52, log_height_finrank_eq_lem_52, logHeight₁_inv]
    rw [div_eq_mul_inv, ← hinv]
    exact hH.1 _ _
  have h_eq_hyp_322 : (k : ℝ) * formHeight ![α (ι l₀) / α (ι l₁)] ≤
      affineHeight (polyDef_118 α P ι k) + 2 * polyDef_74 e α P k := by
    rw [← deriv_coeff_nat_deg_le_lem_6, heq]
    have h1 := hH.1 (polyDef_118 α P ι k l₀ / polyDef_118 α P ι k l₁)
      ((P (ι l₁)).eval (k : K) / (P (ι l₀)).eval (k : K))
    have h2 := hH.2.2.2.1 m (polyDef_118 α P ι k) l₀ l₁ hy₁
    have h3 := witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l₀)
    have h4 := witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l₁)
    linarith
  have hc : (0 : ℝ) ≤ artinGaloisDef_1328 (Module.finrank ℚ K) := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  calc (k : ℝ) = k * 1 := (mul_one _).symm
    _ ≤ k * ((artinGaloisDef_1328 (Module.finrank ℚ K) : ℝ) * formHeight ![α (ι l₀) / α (ι l₁)]) :=
        mul_le_mul_of_nonneg_left hγ hk
    _ = (artinGaloisDef_1328 (Module.finrank ℚ K) : ℝ) * (k * formHeight ![α (ι l₀) / α (ι l₁)]) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h_eq_hyp_322 hc

private theorem fin_place_finrank_exists_of_poly_nat_deg_lem {n e : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (hα : ∀ i, α i ≠ 0) (hP : ∀ i, (P i).natDegree ≤ e) {k m : ℕ} (ι : Fin m → Fin n)
    (hz : ∀ l, (P (ι l)).eval (k : K) ≠ 0) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (polyDef_118 α P ι k l) ≠ v (polyDef_118 α P ι k l')) → v ∈ T) ∧
        Real.log (finPlaceIdealNormIdealDef_4 T) ≤ 4 * (Module.finrank ℚ K : ℝ) * m * polyDef_74 e α P k := by
  classical
  have hH := witt_subspace_eq_lem_386 K
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let g : Fin m ⊕ Fin m → K := Sum.elim (fun l => α (ι l)) fun l => (P (ι l)).eval (k : K)
  have hg : ∀ q, g q ≠ 0 := by
    rintro (l | l)
    · exact hα (ι l)
    · exact hz l
  have hfin : {v : FinitePlace K | ∃ q, v (g q) ≠ 1}.Finite := by
    have hU : {v : FinitePlace K | ∃ q, v (g q) ≠ 1} =
        ⋃ q, Function.mulSupport fun v : FinitePlace K => v (g q) := by
      ext v
      simp [Function.mem_mulSupport]
    rw [hU]
    exact Set.finite_iUnion fun q => FinitePlace.hasFiniteMulSupport (hg q)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · rintro v ⟨l, l', hll⟩
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ l, v (polyDef_118 α P ι k l) = 1 := fun l => by
      have h_step_hyp_15086 := hcon (Sum.inl l)
      have h_log_height_finrank_le_hyp := hcon (Sum.inr l)
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h_step_hyp_15086 h_log_height_finrank_le_hyp
      simp only [polyDef_118, map_mul, map_pow, h_step_hyp_15086, h_log_height_finrank_le_hyp, one_pow, mul_one]
    exact hll (by rw [h1 l, h1 l'])
  · let f : Fin m ⊕ Fin m → FinitePlace K → ℝ := fun q v =>
      if v (g q) ≠ 1 then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0
    have h_le_hyp_4022 : ∀ v : FinitePlace K, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      fun v => Real.log_natCast_nonneg _
    have core_arithmetic_eq_zero_lem_46 : ∀ q v, 0 ≤ f q v := fun q v => by
      by_cases h : v (g q) ≠ 1
      · simp only [f, if_pos h]
        exact h_le_hyp_4022 v
      · simp only [f, if_neg h]
        exact le_rfl
    have hsupp : ∀ q, Function.support (f q) ⊆ (hfin.toFinset : Set (FinitePlace K)) :=
      fun q v core_arithmetic_eq_lem_15176 => by
        rw [Function.mem_support] at core_arithmetic_eq_lem_15176
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hcon
        apply core_arithmetic_eq_lem_15176
        have h1 : v (g q) = 1 := by
          by_contra h
          exact hcon ⟨q, h⟩
        simp [f, h1]
    have hq : ∀ q, (∑ᶠ v, f q v) ≤ 2 * (Module.finrank ℚ K : ℝ) * polyDef_74 e α P k := fun q => by
      have h5 := hH.2.2.2.2 (g q) (hg q)
      rw [div_le_iff₀ hD] at h5
      have hgq : formHeight ![g q] ≤ polyDef_74 e α P k := by
        rcases q with l | l
        · exact (core_arithmetic_eq_lem_11962 K n α (ι l)).trans (witt_subspace_le_of_poly_lem α P k)
        · exact witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l)
      have core_arithmetic_eq_lem_23628 : ∑ᶠ v, f q v ≤ 2 * formHeight ![g q] * (Module.finrank ℚ K : ℝ) := h5
      nlinarith
    have h_log_height_hyp_12 : Real.log (finPlaceIdealNormIdealDef_4 hfin.toFinset) =
        ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      unfold finPlaceIdealNormIdealDef_4
      rw [Real.log_prod]
      intro v _
      exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
    rw [h_log_height_hyp_12]
    calc ∑ v ∈ hfin.toFinset, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
        ≤ ∑ v ∈ hfin.toFinset, ∑ q, f q v := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => by
          rw [Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
          obtain ⟨q, polynomial_rings_eq_lem_774⟩ := core_arithmetic_eq_lem_15176
          calc Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) = f q v := by
                simp only [f, if_pos polynomial_rings_eq_lem_774]
            _ ≤ ∑ q', f q' v :=
                Finset.single_le_sum (f := fun q' => f q' v) (fun q' _ => core_arithmetic_eq_zero_lem_46 q' v) (Finset.mem_univ q)
      _ = ∑ q, ∑ v ∈ hfin.toFinset, f q v := Finset.sum_comm
      _ = ∑ q, ∑ᶠ v, f q v :=
          Finset.sum_congr rfl fun q _ => (finsum_eq_sum_of_support_subset (f q) (hsupp q)).symm
      _ ≤ ∑ _q : Fin m ⊕ Fin m, 2 * (Module.finrank ℚ K : ℝ) * polyDef_74 e α P k :=
          Finset.sum_le_sum fun q _ => hq q
      _ = 4 * (Module.finrank ℚ K : ℝ) * m * polyDef_74 e α P k := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring

private theorem finrank_exp_le_of_fin_place_lem (v : FinitePlace K) {a : K} (ha : a ≠ 0) :
    Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight ![a])) ≤ v a := by
  classical
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hva : 0 < v a := FinitePlace.pos_iff.mpr ha
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hfin : (Function.mulSupport fun v' : FinitePlace K => v' a⁻¹).Finite :=
    FinitePlace.hasFiniteMulSupport hinv
  have hsupp : Function.support (fun v' : FinitePlace K => Real.posLog (v' a⁻¹)) ⊆
      ((insert v hfin.toFinset : Finset (FinitePlace K)) : Set (FinitePlace K)) := by
    intro v' hv'
    rw [Function.mem_support] at hv'
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Function.mem_mulSupport]
    right
    intro h1
    exact hv' (by rw [h1, Real.posLog_one])
  have hs : Real.posLog (v a⁻¹) ≤ ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    exact Finset.single_le_sum (f := fun v' : FinitePlace K => Real.posLog (v' a⁻¹))
      (fun _ _ => Real.posLog_nonneg) (Finset.mem_insert_self v _)
  have hh : ∑ᶠ v' : FinitePlace K, Real.posLog (v' a⁻¹) ≤ logHeight₁ a := by
    rw [← logHeight₁_inv a]
    exact fin_place_log_height_le_of_sum_lem_2 a⁻¹
  have he : logHeight₁ a = (Module.finrank ℚ K : ℝ) * formHeight ![a] := by
    rw [log_height_finrank_eq_lem_52]
    field_simp
  have h1 : Real.log (v a⁻¹) = -Real.log (v a) := by rw [map_inv₀, Real.log_inv]
  have h2 : Real.log (v a⁻¹) ≤ Real.posLog (v a⁻¹) := by
    rw [Real.posLog_apply]
    exact le_max_right _ _
  have diff_on_diff_exists_lem_8 : -((Module.finrank ℚ K : ℝ) * formHeight ![a]) ≤ Real.log (v a) := by linarith
  calc Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight ![a])) ≤ Real.exp (Real.log (v a)) :=
        Real.exp_le_exp.mpr diff_on_diff_exists_lem_8
    _ = v a := Real.exp_log hva

theorem finrank_lt_lem_62 : IsPolyFinrankInjNeZeroPred := by
  intro artinGaloisDef_1328 hL K _ _ n e d hd hn α P hα hP k m ι hι hz
  subst hd
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hα0 : α ≠ 0 := fun h => hα.1 ⟨0, by omega⟩ (by rw [h]; rfl)
  refine ⟨finrank_le_lem_220 hL hn hα, witt_subspace_le_of_poly_nat_deg_lem_2 α P hP hα0 k m ι,
    fun hm => finrank_le_of_poly_inj_lem hL hα hP hι hz hm, fin_place_finrank_exists_of_poly_nat_deg_lem α P hα.1 hP ι hz,
    fun w l => ?_, fun v l => ?_, witt_subspace_le_of_poly_lem_10 α P k, discr_log_le_of_poly_lem α P k⟩
  · have h := witt_subspace_eq_lem_2784 K w.embedding _ (hz l)
    rw [InfinitePlace.norm_embedding_eq] at h
    refine le_trans (Real.exp_le_exp.mpr ?_) h
    exact neg_le_neg (mul_le_mul_of_nonneg_left (witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l)) hD.le)
  · refine le_trans (Real.exp_le_exp.mpr ?_) (finrank_exp_le_of_fin_place_lem v (hz l))
    exact neg_le_neg (mul_le_mul_of_nonneg_left (witt_subspace_le_of_poly_nat_deg_lem α P hP k (ι l)) hD.le)

end Arithmetic2.Roth.Subspace2
