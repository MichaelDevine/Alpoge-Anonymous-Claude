module
public import Proofs.NumberField.NumberFieldMvpolyPoly105

@[expose] public section

namespace AuxNs3019

open Height Height.AdmissibleAbsValues Real Module MvPolynomial

private noncomputable def finsuppDef_58 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma aux_eq_lem_13533 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    finsuppDef_58 k 0 = k.1 := by
  simp [finsuppDef_58]

private lemma aux_eq_lem_1819 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    finsuppDef_58 k 1 = k.2 := by
  simp [finsuppDef_58]

private lemma aux_sym_7992 (D : ℕ) :
    Function.Injective (finsuppDef_58 (D := D)) := by
  intro k k' h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  simp only [aux_eq_lem_13533, aux_eq_lem_1819] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma alg_hom_coeff_eq_of_mvpoly_lem {L : Type*} [Field L] [CharZero L]
    (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (hB : ∀ i, B.degreeOf i ≤ D) (x y : L) :
    aeval ![x, y] B = ∑ k : Fin (D + 1) × Fin (D + 1),
      algebraMap ℚ L (B.coeff (finsuppDef_58 k)) * (x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ)) := by
  rw [aeval_def, eval₂_eq']
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  let F : (Fin 2 →₀ ℕ) → L := fun d ↦ algebraMap ℚ L (B.coeff d) * (x ^ d 0 * y ^ d 1)
  have hsub : B.support ⊆ Finset.univ.image (finsuppDef_58 (D := D)) := by
    intro d hd
    have h0 : d 0 < D + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 0 hd).trans (hB 0))
    have h1 : d 1 < D + 1 := Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hd).trans (hB 1))
    refine Finset.mem_image.mpr ⟨(⟨d 0, h0⟩, ⟨d 1, h1⟩), Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i <;> simp [finsuppDef_58]
  calc ∑ d ∈ B.support, F d = ∑ d ∈ Finset.univ.image (finsuppDef_58 (D := D)), F d :=
        Finset.sum_subset hsub fun d _ hd ↦ by simp [F, notMem_support_iff.mp hd]
    _ = ∑ k : Fin (D + 1) × Fin (D + 1), F (finsuppDef_58 k) :=
        Finset.sum_image fun k _ k' _ h ↦ aux_sym_7992 D h
    _ = _ := by simp [F, aux_eq_lem_13533, aux_eq_lem_1819]

private lemma aux_le_lem_10554 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (z : ℤ) :
    v (z : L) ≤ |(z : ℝ)| := by
  have hn : ∀ n : ℕ, v (n : L) ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      calc v ((n : L) + 1) ≤ v (n : L) + v 1 := v.add_le _ _
        _ ≤ n + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hn n
  · simpa using hn n

private lemma aux_le_lem_2534 {K : Type*} [Field K] [AdmissibleAbsValues K] (x : K)
    (D : ℕ) : logHeight (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) ≤ D * logHeight₁ x := by
  have hx : ∀ _ : Fin D, (![x, 1] : Fin 2 → K) ≠ 0 := fun _ ↦ by simp
  have htable := logHeight_fun_prod_eq (x := fun _ : Fin D ↦ (![x, 1] : Fin 2 → K)) hx
  let f : Fin (D + 1) → Fin D → Fin 2 := fun i a ↦ if (a : ℕ) < i then 0 else 1
  have hcard : ∀ i : Fin (D + 1), (Finset.univ.filter fun a : Fin D ↦ (a : ℕ) < i).card = i := by
    intro i
    have hi : (i : ℕ) ≤ D := Nat.lt_succ_iff.mp i.isLt
    rw [show (Finset.univ.filter fun a : Fin D ↦ (a : ℕ) < i) =
        (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi) by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro ha
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.isLt]
    simp
  have hf : (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) =
      (fun I : Fin D → Fin 2 ↦ ∏ a, (![x, 1] : Fin 2 → K) (I a)) ∘ f := by
    funext i
    simp only [Function.comp, f]
    have aux_sym_1515 : ∀ a : Fin D, (![x, 1] : Fin 2 → K) (if (a : ℕ) < i then 0 else 1) =
        if (a : ℕ) < i then x else 1 := fun a ↦ by split_ifs <;> simp
    simp only [aux_sym_1515, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard]
  rw [hf]
  calc _ ≤ _ := logHeight_comp_le _ _
    _ = _ := by
      rw [htable, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        logHeight₁_eq_logHeight]

private lemma log_le_lem_400 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Finite ι] [Nonempty ι] (a : ι → K) (ha : a ≠ 0) (H : ℝ) (hH : 1 ≤ H)
    (h_step_4221 : ∀ v ∈ archAbsVal (K := K), ∀ i, v (a i) ≤ H)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ i, v (a i) ≤ 1) :
    logHeight a ≤ totalWeight K * log H := by
  have hm : mulHeight a ≤ H ^ totalWeight K := by
    rw [mulHeight_eq ha]
    have h_step_49274 : (archAbsVal.map fun v ↦ ⨆ i, v (a i)).prod ≤ H ^ totalWeight K := by
      rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const']
      exact Multiset.prod_map_le_prod_map₀ _ _
        (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v aux_sym_6589 ↦ ciSup_le (h_step_4221 v aux_sym_6589)
    have h_step_46951 : ∏ᶠ v : nonarchAbsVal, ⨆ i, v.val (a i) ≤ 1 := by
      rcases (Function.mulSupport fun v : (nonarchAbsVal : Set (AbsoluteValue K ℝ)) ↦
          ⨆ i, v.val (a i)).finite_or_infinite with hf | hf
      · rw [finprod_eq_prod _ hf]
        exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          fun v _ ↦ ciSup_le (hnon v.val v.prop)
      · rw [finprod_of_infinite_mulSupport hf]
    calc _ ≤ H ^ totalWeight K * 1 := mul_le_mul h_step_49274 h_step_46951
          (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _) (by positivity)
      _ = _ := mul_one _
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos a) hm

theorem aux_lem_31330 : AuxNs3432 := by
  intro L _ _ B D H x y hH hB hcoeff
  let A : Fin 2 × (Fin (D + 1) × Fin (D + 1)) → L := fun aux_sym_7353 ↦
    if aux_sym_7353.1 = 0 then algebraMap ℚ L (B.coeff (finsuppDef_58 aux_sym_7353.2))
    else if aux_sym_7353.2 = 0 then 1 else 0
  let m : Fin (D + 1) × Fin (D + 1) → L := fun k ↦ x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ)
  have aux_sym_8385 : (![aeval ![x, y] B, 1] : Fin 2 → L) = fun j ↦ ∑ k, A (j, k) * m k := by
    funext j
    fin_cases j
    · simp [A, m, alg_hom_coeff_eq_of_mvpoly_lem B D hB x y]
    · simp [A, m]
  have h_step_7688 := logHeight_linearMap_apply_le A m
  rw [← aux_sym_8385, ← logHeight₁_eq_logHeight] at h_step_7688
  have h_step_37854 : A ≠ 0 := Function.ne_iff.mpr ⟨(1, 0), by simp [A]⟩
  have hA : logHeight A ≤ totalWeight L * log H := by
    refine log_le_lem_400 A h_step_37854 H hH (fun v _ aux_sym_7353 ↦ ?_) fun v aux_sym_6589 aux_sym_7353 ↦ ?_
    · obtain ⟨z, hz, h_step_44395⟩ := hcoeff (finsuppDef_58 aux_sym_7353.2)
      simp only [A]
      split_ifs
      · rw [hz, map_intCast]
        exact (aux_le_lem_10554 v z).trans h_step_44395
      · rw [map_one]
        exact hH
      · rw [map_zero]
        linarith
    · obtain ⟨z, hz, -⟩ := hcoeff (finsuppDef_58 aux_sym_7353.2)
      simp only [A]
      split_ifs
      · rw [hz, map_intCast]
        exact (isNonarchimedean v aux_sym_6589).apply_intCast_le_one (by simp) (map_one v)
          (fun a ↦ map_neg_eq_map v a) (n := z)
      · rw [map_one]
      · rw [map_zero]
        exact zero_le_one
  have hu : ∀ z : L, (fun i : Fin (D + 1) ↦ z ^ (i : ℕ)) ≠ 0 :=
    fun z ↦ Function.ne_iff.mpr ⟨0, by simp⟩
  have hm : logHeight m = logHeight (fun i : Fin (D + 1) ↦ x ^ (i : ℕ)) +
      logHeight (fun i : Fin (D + 1) ↦ y ^ (i : ℕ)) := logHeight_fun_mul_eq (hu x) (hu y)
  have hcard : (Nat.card (Fin (D + 1) × Fin (D + 1)) : ℝ) = ((D : ℝ) + 1) * ((D : ℝ) + 1) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
    push_cast
    ring
  rw [hcard, Real.log_mul (by positivity) (by positivity), hm] at h_step_7688
  have hpx := aux_le_lem_2534 x D
  have hpy := aux_le_lem_2534 y D
  have h_step_50472 : (totalWeight L : ℝ) = finrank ℚ L := by
    exact_mod_cast NumberField.totalWeight_eq_finrank L
  rw [h_step_50472] at h_step_7688 hA
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  change logHeight₁ (aeval ![x, y] B) / finrank ℚ L ≤ log H + 2 * log (D + 1) +
    D * (logHeight₁ x / finrank ℚ L + logHeight₁ y / finrank ℚ L)
  rw [div_le_iff₀ hn]
  have aux_sym_4200 : (log H + 2 * log (D + 1) +
      D * (logHeight₁ x / finrank ℚ L + logHeight₁ y / finrank ℚ L)) * finrank ℚ L =
      finrank ℚ L * (log H + 2 * log (D + 1)) + D * logHeight₁ x + D * logHeight₁ y := by
    field_simp
    ring
  rw [aux_sym_4200]
  linear_combination h_step_7688 + hA + hpx + hpy

end AuxNs3019
