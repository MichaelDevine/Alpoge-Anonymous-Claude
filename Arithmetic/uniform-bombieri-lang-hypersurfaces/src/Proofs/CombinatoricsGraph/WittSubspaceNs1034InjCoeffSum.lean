module
public import Proofs.PolynomialRings.WittSubspaceNs1034MvpolyPolyFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial NumberField Module Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Arithmetic2.V (abelianHeightsDef_36)

namespace CombinatoricsGraphNs1074

variable {F : Type} [Field F] [NumberField F]

theorem inj_coeff_sum_eq_zero_lem : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, NumberField.house]

theorem combinatorics_graph_eq_zero_lem_338 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (n : ℕ) : logHeightFinrankDef_2 (n : 𝓞 F) = artinGaloisDef n := by
  simpa using ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem combinatorics_graph_eq_zero_lem_362 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  simpa [artinGaloisDef] using combinatorics_graph_eq_zero_lem_338 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 1

theorem abs_sum_prod_le_lem_4 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    logHeightFinrankDef_2 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, logHeightFinrankDef_2 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [combinatorics_graph_eq_zero_lem_362 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem abs_le_lem_486 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) (x : 𝓞 F) (n : ℕ) : logHeightFinrankDef_2 (x ^ n) ≤ n * logHeightFinrankDef_2 x := by
  simpa using abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 (Finset.range n) (fun _ => x)

theorem deg_le_lem_22 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, logHeightFinrankDef_2 (y j) ≤ B) : logHeightFinrankDef_2 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans (Finset.sum_le_sum fun j _ =>
    (abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem card_sum_le_lem_26 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, logHeightFinrankDef_2 (g i) ≤ B) : logHeightFinrankDef_2 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inj_coeff_sum_eq_zero_lem, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (logHeightFinrankDef_2 (g a)) (logHeightFinrankDef_2 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_card_le_of_matrix_lem_10 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, logHeightFinrankDef_2 (A i j) ≤ B) :
    logHeightFinrankDef_2 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_abs_hyp_36 : ∀ π : Equiv.Perm μ, logHeightFinrankDef_2 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : logHeightFinrankDef_2 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 _ 0).2.2.1]
  refine (card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ (by positivity) fun π _ => h_abs_hyp_36 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem coeff_le_of_mvpoly_poly_lem_62 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, logHeightFinrankDef_2 (P.coeff m) ≤ A) (hQ : ∀ m, logHeightFinrankDef_2 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    logHeightFinrankDef_2 ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem coeff_le_of_mvpoly_poly_lem_32 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, logHeightFinrankDef_2 (P.coeff m) ≤ A) (hQ : ∀ m, logHeightFinrankDef_2 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    logHeightFinrankDef_2 ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem coeff_le_of_mvpoly_poly_lem_22 {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, logHeightFinrankDef_2 (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : logHeightFinrankDef_2 ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [inj_coeff_sum_eq_zero_lem]

theorem coeff_le_of_mvpoly_poly_lem_72 {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, logHeightFinrankDef_2 (P.coeff m) ≤ A) (m : κ →₀ ℕ) : logHeightFinrankDef_2 ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, inj_coeff_sum_eq_zero_lem]
    exact hA

theorem coeff_le_lem_140 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s m : ι →₀ ℕ) :
    logHeightFinrankDef_2 ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [combinatorics_graph_eq_zero_lem_362 witt_subspace_eq_of_mvpoly_poly_lem_350]
  · rw [inj_coeff_sum_eq_zero_lem]

theorem mvpoly_poly_coeff_le_lem_162 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {ι : Type} (s : ι) (m : ι →₀ ℕ) : logHeightFinrankDef_2 ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact coeff_le_lem_140 witt_subspace_eq_of_mvpoly_poly_lem_350 _ m


theorem coeff_le_of_mvpoly_poly_lem_50 (witt_subspace_eq_of_mvpoly_poly_lem_350 : InfPlaceFinrankLogStruct4) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, logHeightFinrankDef_2 (den.coeff m) ≤ B) (hnum : ∀ l m, logHeightFinrankDef_2 ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : MvpolyPolyAbsStruct α β μ →₀ ℕ) : logHeightFinrankDef_2 ((mvpolyPolyAbsDef_8 den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → MvpolyPolyAbsStruct α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := coeff_le_of_mvpoly_poly_lem_62 witt_subspace_eq_of_mvpoly_poly_lem_350 (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact coeff_le_of_mvpoly_poly_lem_22 hB (coeff_le_of_mvpoly_poly_lem_72 hinj hB hden) _ m)
      (coeff_le_of_mvpoly_poly_lem_72 hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [mvpolyPolyAbsDef_8]
    linarith
  · cases s
    · have h := coeff_le_of_mvpoly_poly_lem_62 witt_subspace_eq_of_mvpoly_poly_lem_350 (mvpoly_poly_coeff_le_lem_162 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 (Sum.inr (Sum.inl 1)))
        (coeff_le_of_mvpoly_poly_lem_22 hB (coeff_le_of_mvpoly_poly_lem_72 hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [mvpolyPolyAbsDef_8]
      linarith
    · have h := coeff_le_of_mvpoly_poly_lem_62 witt_subspace_eq_of_mvpoly_poly_lem_350 (mvpoly_poly_coeff_le_lem_162 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 (Sum.inr (Sum.inl 2)))
        (coeff_le_lem_140 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [mvpolyPolyAbsDef_8, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := coeff_le_of_mvpoly_poly_lem_62 witt_subspace_eq_of_mvpoly_poly_lem_350 (mvpoly_poly_coeff_le_lem_162 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (coeff_le_of_mvpoly_poly_lem_32 witt_subspace_eq_of_mvpoly_poly_lem_350 (coeff_le_of_mvpoly_poly_lem_22 le_rfl (coeff_le_lem_140 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (coeff_le_of_mvpoly_poly_lem_22 le_rfl (mvpoly_poly_coeff_le_lem_162 (F := F) witt_subspace_eq_of_mvpoly_poly_lem_350 (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [mvpolyPolyAbsDef_8, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem tot_deg_le_of_mvpoly_poly_lem_274 {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (h_step_hyp_18768 : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (mvpolyPolyAbsDef_8 den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_8]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → MvpolyPolyAbsStruct α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → MvpolyPolyAbsStruct α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [mvpolyPolyAbsDef_8]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → MvpolyPolyAbsStruct α β μ) den).trans hden
      omega
    · simp only [mvpolyPolyAbsDef_8]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [mvpolyPolyAbsDef_8]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → MvpolyPolyAbsStruct α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := h_step_hyp_18768 i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end CombinatoricsGraphNs1074

open CombinatoricsGraphNs1074 in
theorem combinatorics_graph_eq_lem_3524 : IsPolynomialRingsEqPred818 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 short bound sum_le_lem_524 h_step_hyp_8120 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨LinearRecurrenceNs138, hCs⟩ := short d μ
  obtain ⟨CoreArithmeticNs2008, hCB⟩ := sum_le_lem_524 d
  obtain ⟨CombinatoricsGraphNs1088, h_tot_deg_le_hyp_6⟩ := bound γ α den
  choose CoreArithmeticNs3504 h_le_hyp_12796 using fun l => bound γ α (num l)
  set N : ℕ := CombinatoricsGraphNs1088 + ∑ l, CoreArithmeticNs3504 l
  have h_le_hyp_6626 : CombinatoricsGraphNs1088 ≤ N := Nat.le_add_right _ _
  have h_le_hyp_1766 : ∀ l, CoreArithmeticNs3504 l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set AbelianHeightsNs490 : ℕ := ∑ i, Finsupp.degree (mon i)
  have h_deg_hyp_18 : ∀ i, Finsupp.degree (mon i) ≤ AbelianHeightsNs490 := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + AbelianHeightsNs490 * k + |LinearRecurrenceNs138| + 1 with hW
  set cG : ℝ := N * K + |CoreArithmeticNs2008| with polyCoeffSumDef_2
  set cm : ℝ := W + |LinearRecurrenceNs138| with abs_eq_lem_1044
  set cont_det_eq_of_matrix_lem : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with h_eq_hyp_6200
  set C : ℝ := k + N * K + (d * (N * K) + |CoreArithmeticNs2008|) + cG + (a * k + E * cG) + 2 * W + cm + cont_det_eq_of_matrix_lem + (d + 1) * |CoreArithmeticNs2008| +
    (N + 2) + ((N + a + E + AbelianHeightsNs490 + 2 : ℕ) : ℝ) + |LinearRecurrenceNs138| with hC
  have h_eq_hyp_7472 := abs_nonneg CoreArithmeticNs2008
  have h_le_hyp_10382 := abs_nonneg LinearRecurrenceNs138
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have polynomial_rings_not_lem_24 : 0 ≤ (N : ℝ) * K := by positivity
  have convexMeasureDef_106 : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have polynomial_rings_le_lem_1608 : 0 ≤ cG := by rw [polyCoeffSumDef_2]; positivity
  have polynomial_rings_le_lem_1756 : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have polynomial_rings_le_lem_1080 : 0 ≤ W := by
    have : 0 ≤ (AbelianHeightsNs490 : ℝ) * k := by positivity
    linarith
  have val_fld_6070 : 0 ≤ cm := by linarith
  have h_ne_zero_hyp_1104 : 0 ≤ cont_det_eq_of_matrix_lem := by rw [h_eq_hyp_6200]; positivity
  have h_le_hyp_3226 : 0 ≤ ((d : ℝ) + 1) * |CoreArithmeticNs2008| := by positivity
  have h_le_hyp_20 : 0 ≤ ((N + a + E + AbelianHeightsNs490 + 2 : ℕ) : ℝ) := by positivity
  have val_fld_5594 : 0 ≤ C := by linarith
  refine ⟨C, val_fld_5594, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ h_le_hyp_10326 hP hrel
  have h_le_hyp_2258 : 1 ≤ discrLogAbsDef_6 F := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).1
  have h_le_hyp_4602 : 1 ≤ ρ * J := h_le_hyp_2258.trans hP.discr
  have h_lt_hyp_1466 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_le_hyp_5436 : ρ * J ≤ J := mul_le_of_le_one_left h_lt_hyp_1466.le h_le_hyp_10326
  have hJ1 : 1 ≤ J := by linarith
  have h_le_hyp_554 : discrLogAbsDef_6 F ≤ J := hP.discr.trans h_le_hyp_5436
  have h_abs_le_hyp_124 : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h h_lt_hyp_1466.le
  have h_le_hyp_7752 : 0 ≤ (k : ℝ) * J := by positivity
  have h_step_hyp_28052 : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, logHeightFinrankDef_2 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_lt_hyp_1466.le)
  have h_le_hyp_15204 : ∀ g, logHeightFinrankDef_2 (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have h_mem_hyp_3330 : ∀ l, logHeightFinrankDef_2 (z l) ≤ K * J := fun l => by linarith [hz l]
  have h_abs_le_hyp_110 : CoreArithmeticNs2008 * discrLogAbsDef_6 F ≤ |CoreArithmeticNs2008| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self CoreArithmeticNs2008) (by linarith)).trans (mul_le_mul_of_nonneg_left h_le_hyp_554 h_eq_hyp_7472)
  have h_abs_le_hyp_160 : LinearRecurrenceNs138 * discrLogAbsDef_6 F ≤ |LinearRecurrenceNs138| * discrLogAbsDef_6 F := mul_le_mul_of_nonneg_right (le_abs_self LinearRecurrenceNs138) (by linarith)
  have h_abs_le_hyp_58 : |LinearRecurrenceNs138| * discrLogAbsDef_6 F ≤ |LinearRecurrenceNs138| * J := mul_le_mul_of_nonneg_left h_le_hyp_554 h_le_hyp_10382
  set D := abelianHeightsDef_36 c (z ∘ Sum.inl) den with h_step_hyp_8568
  have h_prod_le_hyp_10 : logHeightFinrankDef_2 D ≤ N * K * J := by
    have h := (h_tot_deg_le_hyp_6.2 F c (K * J) (by linarith) h_le_hyp_15204).2 (z ∘ Sum.inl) fun l => h_mem_hyp_3330 _
    have : (CombinatoricsGraphNs1088 : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_6626) (by linarith)
    linarith
  obtain ⟨ζ, prop_fld_972, hζ, hG, hnorm⟩ := hCB F hd D (logHeightFinrankDef_2 D) hP.artin_galois_ne_zero_of_matrix_det_lem le_rfl
  have h_le_hyp_14222 : logHeightFinrankDef_2 (ζ * D) ≤ cG * J := by rw [polyCoeffSumDef_2]; linarith
  have h_log_hyp_28 : logHeightFinrankDef_2 ζ ≤ (d * (N * K) + |CoreArithmeticNs2008|) * J := by
    have := mul_le_mul_of_nonneg_left h_prod_le_hyp_10 (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, logHeightFinrankDef_2 (y i) ≤ AbelianHeightsNs490 * k * J := fun i =>
    (deg_le_lem_22 witt_subspace_eq_of_mvpoly_poly_lem_350 (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_deg_hyp_18 i) (by positivity))
  set h_step_hyp_53746 : ℝ := r * J + AbelianHeightsNs490 * k * J + |LinearRecurrenceNs138| * discrLogAbsDef_6 F with h_mvpoly_poly_hyp_44
  have h_mem_hyp_1882 : 0 < r * J := mul_pos hr h_lt_hyp_1466
  have h_le_hyp_9810 : 0 ≤ h_step_hyp_53746 := by
    have : 0 ≤ (AbelianHeightsNs490 : ℝ) * k * J := by positivity
    have : 0 ≤ |LinearRecurrenceNs138| * discrLogAbsDef_6 F := mul_nonneg h_le_hyp_10382 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp h_step_hyp_53746⌉₊
  have h_exp_le_hyp_80 : 1 ≤ Real.exp h_step_hyp_53746 := Real.one_le_exp h_le_hyp_9810
  have h_exp_le_hyp_40 : Real.exp h_step_hyp_53746 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_exp_le_hyp_80.trans h_exp_le_hyp_40
  have hw0 : 0 < w := hw1
  have h_lt_hyp_888 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_log_le_hyp_86 : h_step_hyp_53746 ≤ Real.log w := (Real.log_exp h_step_hyp_53746).symm.le.trans (Real.log_le_log (Real.exp_pos _) h_exp_le_hyp_40)
  have h_log_le_hyp_892 : Real.log w ≤ h_step_hyp_53746 + 1 := by
    have h_exp_lt_hyp_8 : (w : ℝ) < Real.exp h_step_hyp_53746 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_step_hyp_53746 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_step_hyp_53746).le
      linarith
    exact (Real.log_le_log h_lt_hyp_888 h2).trans (Real.log_exp _).le
  have h_log_le_hyp_146 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have h_step_hyp_15576 : logHeightFinrankDef_2 (w : 𝓞 F) = Real.log w := by
    rw [combinatorics_graph_eq_zero_lem_338 witt_subspace_eq_of_mvpoly_poly_lem_350]
    unfold artinGaloisDef
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, diff_det_eq_of_matrix_lem_6, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hCs F hd y w (r * J) (AbelianHeightsNs490 * k * J) h_mem_hyp_1882.le hy (by linarith) hrel
  have h_step_hyp_34698 : ∀ b i, logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [abs_eq_lem_1044]
    linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 b i).1]
  have h_norm_le_hyp_118 : ∀ b, logHeightFinrankDef_2 (t b) ≤ 2 * W * J := fun b => by linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 b b).2.1]
  have h_step_hyp_13546 : ∀ b i, logHeightFinrankDef_2 (v b i) ≤ 2 * W * J := fun b i => by linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 b i).2.2]
  set x : MvpolyPolyAbsStruct α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = abelianHeightsDef_36 c (z ∘ Sum.inl) g := fun g =>
    h_step_hyp_8120 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, logHeightFinrankDef_2 ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((h_tot_deg_le_hyp_6.2 F c (ρ * J) h_le_hyp_4602 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_6626) (by linarith))
  have hnum : ∀ l m, logHeightFinrankDef_2 ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((h_le_hyp_12796 l).2 F c (ρ * J) h_le_hyp_4602 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_1766 l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, prop_fld_972, diff_det_eq_of_matrix_lem_6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← h_step_hyp_8568, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (h_abs_le_hyp_124 _ (by linarith))
    · fin_cases i
      · exact h_log_hyp_28.trans (h_abs_le_hyp_124 _ (by linarith))
      · exact h_le_hyp_14222.trans (h_abs_le_hyp_124 _ (by linarith))
      · show logHeightFinrankDef_2 (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 (ζ * D) E).trans (mul_le_mul_of_nonneg_left h_le_hyp_14222 (Nat.cast_nonneg E))
        have h4 := h_abs_le_hyp_124 (a * k + E * cG) (by linarith)
        linarith
      · show logHeightFinrankDef_2 (w : 𝓞 F) ≤ C * J
        have := h_abs_le_hyp_124 (2 * W) (by linarith)
        linarith
    · show logHeightFinrankDef_2 (t b) ≤ C * J
      have := h_abs_le_hyp_124 (2 * W) (by linarith)
      linarith [h_norm_le_hyp_118 b]
    · cases s
      · show logHeightFinrankDef_2 (v b i) ≤ C * J
        have := h_abs_le_hyp_124 (2 * W) (by linarith)
        linarith [h_step_hyp_13546 b i]
      · exact (h_step_hyp_34698 b i).trans (h_abs_le_hyp_124 _ (by linarith))
  ·
    have := h_abs_le_hyp_124 W (by linarith)
    linarith
  ·
    intro b j
    show logHeightFinrankDef_2 (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * discrLogAbsDef_6 F
    have := mul_le_mul_of_nonneg_right (show |LinearRecurrenceNs138| ≤ C by linarith) (show 0 ≤ discrLogAbsDef_6 F by linarith)
    linarith [(supp_coeff_le_of_mvpoly_poly_lem_80 b j).1]
  ·
    show (d : ℝ) * logHeightFinrankDef_2 (ζ * D) ≤ artinGaloisDef (Algebra.norm ℤ (ζ * D)) + C * discrLogAbsDef_6 F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * CoreArithmeticNs2008 * discrLogAbsDef_6 F ≤ ((d : ℝ) + 1) * |CoreArithmeticNs2008| * discrLogAbsDef_6 F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self CoreArithmeticNs2008) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |CoreArithmeticNs2008| ≤ C by linarith) (show 0 ≤ discrLogAbsDef_6 F by linarith)
    linarith
  ·
    show logHeightFinrankDef_2 (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (ζ * D) D).1
    have h4 := det_card_le_of_matrix_lem_10 witt_subspace_eq_of_mvpoly_poly_lem_350 (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg val_fld_6070 h_lt_hyp_1466.le) fun b j => h_step_hyp_34698 b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ cont_det_eq_of_matrix_lem * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [h_eq_hyp_6200]
      linarith
    have core_arithmetic_eq_lem_23628 := h_abs_le_hyp_124 (cG + N * K + W + cont_det_eq_of_matrix_lem) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := tot_deg_le_of_mvpoly_poly_lem_274 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((h_tot_deg_le_hyp_6.1 _ c).trans h_le_hyp_6626) (fun l => ((h_le_hyp_12796 l).1 _ c).trans (h_le_hyp_1766 l)) h_deg_hyp_18 q
      have h' : ((mvpolyPolyAbsDef_8 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + AbelianHeightsNs490 + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := coeff_le_of_mvpoly_poly_lem_50 witt_subspace_eq_of_mvpoly_poly_lem_350 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
