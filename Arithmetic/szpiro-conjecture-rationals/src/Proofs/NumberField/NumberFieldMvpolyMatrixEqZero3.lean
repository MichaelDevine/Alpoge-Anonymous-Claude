module
public import Proofs.NumberField.NumberFieldMvpolyMatrix65

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

namespace AuxNs6754

variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_zero_lem_460 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_2211, NumberField.house]

theorem aux_eq_lem_9112 (aux_sym_8186 : numberFieldPlaceDef_4) (n : ℕ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := by
  simpa using ((aux_sym_8186 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem aux_eq_zero_lem_1262 (aux_sym_8186 : numberFieldPlaceDef_4) : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  simpa [aux_sym_17] using aux_eq_lem_9112 (F := F) aux_sym_8186 1

theorem prod_le_lem_46 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    aux_sym_2211 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, aux_sym_2211 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1262 aux_sym_8186]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((aux_sym_8186 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem aux_le_lem_2234 (aux_sym_8186 : numberFieldPlaceDef_4) (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  simpa using prod_le_lem_46 aux_sym_8186 (Finset.range n) (fun _ => x)

theorem aux_le_lem_2639 (aux_sym_8186 : numberFieldPlaceDef_4) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, aux_sym_2211 (y j) ≤ B) : aux_sym_2211 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (prod_le_lem_46 aux_sym_8186 _ _).trans (Finset.sum_le_sum fun j _ =>
    (aux_le_lem_2234 aux_sym_8186 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem card_sum_le_lem_12 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, aux_sym_2211 (g i) ≤ B) : aux_sym_2211 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_460, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((aux_sym_8186 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (aux_sym_2211 (g a)) (aux_sym_2211 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem det_le_of_matrix_lem_3 (aux_sym_8186 : numberFieldPlaceDef_4) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, aux_sym_2211 (A i j) ≤ B) :
    aux_sym_2211 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_step_12338 : ∀ π : Equiv.Perm μ, aux_sym_2211 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : aux_sym_2211 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (prod_le_lem_46 aux_sym_8186 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((aux_sym_8186 F).2 _ 0).2.2.1]
  refine (card_sum_le_lem_12 aux_sym_8186 _ _ (by positivity) fun π _ => h_step_12338 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem coeff_le_of_mvpoly_lem_33 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, aux_sym_2211 (P.coeff m) ≤ A) (hQ : ∀ m, aux_sym_2211 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    aux_sym_2211 ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((aux_sym_8186 F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((aux_sym_8186 F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem coeff_le_of_mvpoly_lem_18 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, aux_sym_2211 (P.coeff m) ≤ A) (hQ : ∀ m, aux_sym_2211 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    aux_sym_2211 ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((aux_sym_8186 F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem coeff_le_of_mvpoly_lem_14 {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, aux_sym_2211 (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : aux_sym_2211 ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [aux_eq_zero_lem_460]

theorem coeff_le_of_mvpoly_lem_37 {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, aux_sym_2211 (P.coeff m) ≤ A) (m : κ →₀ ℕ) : aux_sym_2211 ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, aux_eq_zero_lem_460]
    exact hA

theorem coeff_le_lem_40 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s m : ι →₀ ℕ) :
    aux_sym_2211 ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [aux_eq_zero_lem_1262 aux_sym_8186]
  · rw [aux_eq_zero_lem_460]

theorem mvpoly_coeff_le_lem_50 (aux_sym_8186 : numberFieldPlaceDef_4) {ι : Type} (s : ι) (m : ι →₀ ℕ) : aux_sym_2211 ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact coeff_le_lem_40 aux_sym_8186 _ m


theorem coeff_le_of_mvpoly_lem_27 (aux_sym_8186 : numberFieldPlaceDef_4) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, aux_sym_2211 (den.coeff m) ≤ B) (hnum : ∀ l m, aux_sym_2211 ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : auxDef_117 α β μ →₀ ℕ) : aux_sym_2211 ((mvpolyDef_41 den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → auxDef_117 α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := coeff_le_of_mvpoly_lem_33 aux_sym_8186 (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact coeff_le_of_mvpoly_lem_14 hB (coeff_le_of_mvpoly_lem_37 hinj hB hden) _ m)
      (coeff_le_of_mvpoly_lem_37 hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [mvpolyDef_41]
    linarith
  · cases s
    · have h := coeff_le_of_mvpoly_lem_33 aux_sym_8186 (mvpoly_coeff_le_lem_50 (F := F) aux_sym_8186 (Sum.inr (Sum.inl 1)))
        (coeff_le_of_mvpoly_lem_14 hB (coeff_le_of_mvpoly_lem_37 hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [mvpolyDef_41]
      linarith
    · have h := coeff_le_of_mvpoly_lem_33 aux_sym_8186 (mvpoly_coeff_le_lem_50 (F := F) aux_sym_8186 (Sum.inr (Sum.inl 2)))
        (coeff_le_lem_40 (F := F) aux_sym_8186
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [mvpolyDef_41, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := coeff_le_of_mvpoly_lem_33 aux_sym_8186 (mvpoly_coeff_le_lem_50 (F := F) aux_sym_8186 (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (coeff_le_of_mvpoly_lem_18 aux_sym_8186 (coeff_le_of_mvpoly_lem_14 le_rfl (coeff_le_lem_40 (F := F) aux_sym_8186
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (coeff_le_of_mvpoly_lem_14 le_rfl (mvpoly_coeff_le_lem_50 (F := F) aux_sym_8186 (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [mvpolyDef_41, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem mvpoly_le_of_finsupp_lem {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (h_step_16576 : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (mvpolyDef_41 den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [mvpolyDef_41]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → auxDef_117 α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → auxDef_117 α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [mvpolyDef_41]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → auxDef_117 α β μ) den).trans hden
      omega
    · simp only [mvpolyDef_41]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [mvpolyDef_41]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → auxDef_117 α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := h_step_16576 i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end AuxNs6754

open AuxNs6754 in
theorem aux_lem_19114 : auxDef_7225 := by
  intro aux_sym_8186 short bound aux_sym_3944 h_step_7141 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨aux_sym_8737, hCs⟩ := short d μ
  obtain ⟨aux_sym_5273, hCB⟩ := aux_sym_3944 d
  obtain ⟨aux_sym_10849, h_step_3918⟩ := bound γ α den
  choose aux_sym_9563 h_step_45970 using fun l => bound γ α (num l)
  set N : ℕ := aux_sym_10849 + ∑ l, aux_sym_9563 l
  have h_step_23738 : aux_sym_10849 ≤ N := Nat.le_add_right _ _
  have h_step_6621 : ∀ l, aux_sym_9563 l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set aux_sym_9049 : ℕ := ∑ i, Finsupp.degree (mon i)
  have h_step_47546 : ∀ i, Finsupp.degree (mon i) ≤ aux_sym_9049 := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + aux_sym_9049 * k + |aux_sym_8737| + 1 with hW
  set cG : ℝ := N * K + |aux_sym_5273| with aux_sym_4071
  set cm : ℝ := W + |aux_sym_8737| with aux_sym_7610
  set det_continuous_of_matrix_lem : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with h_step_35676
  set C : ℝ := k + N * K + (d * (N * K) + |aux_sym_5273|) + cG + (a * k + E * cG) + 2 * W + cm + det_continuous_of_matrix_lem + (d + 1) * |aux_sym_5273| +
    (N + 2) + ((N + a + E + aux_sym_9049 + 2 : ℕ) : ℝ) + |aux_sym_8737| with hC
  have h_step_42860 := abs_nonneg aux_sym_5273
  have h_step_37019 := abs_nonneg aux_sym_8737
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have aux_sym_6544 : 0 ≤ (N : ℝ) * K := by positivity
  have aux_sym_1186 : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have aux_sym_9071 : 0 ≤ cG := by rw [aux_sym_4071]; positivity
  have aux_sym_9878 : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have aux_sym_6223 : 0 ≤ W := by
    have : 0 ≤ (aux_sym_9049 : ℝ) * k := by positivity
    linarith
  have aux_sym_9923 : 0 ≤ cm := by linarith
  have h_step_30105 : 0 ≤ det_continuous_of_matrix_lem := by rw [h_step_35676]; positivity
  have h_step_11793 : 0 ≤ ((d : ℝ) + 1) * |aux_sym_5273| := by positivity
  have h_step_132 : 0 ≤ ((N + a + E + aux_sym_9049 + 2 : ℕ) : ℝ) := by positivity
  have aux_sym_9176 : 0 ≤ C := by linarith
  refine ⟨C, aux_sym_9176, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ h_step_36804 hP hrel
  have h_step_8284 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_16697 : 1 ≤ ρ * J := h_step_8284.trans hP.discr
  have h_step_35628 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have h_step_19538 : ρ * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_36804
  have hJ1 : 1 ≤ J := by linarith
  have h_step_2009 : aux_sym_7133 F ≤ J := hP.discr.trans h_step_19538
  have h_step_23322 : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h h_step_35628.le
  have h_step_27728 : 0 ≤ (k : ℝ) * J := by positivity
  have h_step_24797 : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, aux_sym_2211 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 h_step_35628.le)
  have h_step_55273 : ∀ g, aux_sym_2211 (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have h_step_43403 : ∀ l, aux_sym_2211 (z l) ≤ K * J := fun l => by linarith [hz l]
  have h_step_19587 : aux_sym_5273 * aux_sym_7133 F ≤ |aux_sym_5273| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_5273) (by linarith)).trans (mul_le_mul_of_nonneg_left h_step_2009 h_step_42860)
  have h_step_32569 : aux_sym_8737 * aux_sym_7133 F ≤ |aux_sym_8737| * aux_sym_7133 F := mul_le_mul_of_nonneg_right (le_abs_self aux_sym_8737) (by linarith)
  have h_step_9588 : |aux_sym_8737| * aux_sym_7133 F ≤ |aux_sym_8737| * J := mul_le_mul_of_nonneg_left h_step_2009 h_step_37019
  set D := aux_sym_636 c (z ∘ Sum.inl) den with h_step_7547
  have h_step_19628 : aux_sym_2211 D ≤ N * K * J := by
    have h := (h_step_3918.2 F c (K * J) (by linarith) h_step_55273).2 (z ∘ Sum.inl) fun l => h_step_43403 _
    have : (aux_sym_10849 : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_23738) (by linarith)
    linarith
  obtain ⟨ζ, aux_sym_4691, hζ, hG, hnorm⟩ := hCB F hd D (aux_sym_2211 D) hP.aux_sym_3930 le_rfl
  have h_step_51441 : aux_sym_2211 (ζ * D) ≤ cG * J := by rw [aux_sym_4071]; linarith
  have h_step_2535 : aux_sym_2211 ζ ≤ (d * (N * K) + |aux_sym_5273|) * J := by
    have := mul_le_mul_of_nonneg_left h_step_19628 (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, aux_sym_2211 (y i) ≤ aux_sym_9049 * k * J := fun i =>
    (aux_le_lem_2639 aux_sym_8186 (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_47546 i) (by positivity))
  set h_step_47567 : ℝ := r * J + aux_sym_9049 * k * J + |aux_sym_8737| * aux_sym_7133 F with h_step_13688
  have h_step_23810 : 0 < r * J := mul_pos hr h_step_35628
  have h_step_34973 : 0 ≤ h_step_47567 := by
    have : 0 ≤ (aux_sym_9049 : ℝ) * k * J := by positivity
    have : 0 ≤ |aux_sym_8737| * aux_sym_7133 F := mul_nonneg h_step_37019 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp h_step_47567⌉₊
  have h_step_34010 : 1 ≤ Real.exp h_step_47567 := Real.one_le_exp h_step_34973
  have h_step_23441 : Real.exp h_step_47567 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast h_step_34010.trans h_step_23441
  have hw0 : 0 < w := hw1
  have h_step_22472 : (0 : ℝ) < w := by exact_mod_cast hw0
  have h_step_4315 : h_step_47567 ≤ Real.log w := (Real.log_exp h_step_47567).symm.le.trans (Real.log_le_log (Real.exp_pos _) h_step_23441)
  have h_step_42430 : Real.log w ≤ h_step_47567 + 1 := by
    have h_step_46664 : (w : ℝ) < Real.exp h_step_47567 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (h_step_47567 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos h_step_47567).le
      linarith
    exact (Real.log_le_log h_step_22472 h2).trans (Real.log_exp _).le
  have h_step_6928 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have h_step_13752 : aux_sym_2211 (w : 𝓞 F) = Real.log w := by
    rw [aux_eq_lem_9112 aux_sym_8186]
    unfold aux_sym_17
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, aux_sym_6395, aux_sym_7917⟩ := hCs F hd y w (r * J) (aux_sym_9049 * k * J) h_step_23810.le hy (by linarith) hrel
  have h_step_30578 : ∀ b i, aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [aux_sym_7610]
    linarith [(aux_sym_7917 b i).1]
  have h_step_37723 : ∀ b, aux_sym_2211 (t b) ≤ 2 * W * J := fun b => by linarith [(aux_sym_7917 b b).2.1]
  have h_step_11949 : ∀ b i, aux_sym_2211 (v b i) ≤ 2 * W * J := fun b i => by linarith [(aux_sym_7917 b i).2.2]
  set x : auxDef_117 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have aux_sym_398 : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = aux_sym_636 c (z ∘ Sum.inl) g := fun g =>
    h_step_7141 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, aux_sym_2211 ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((h_step_3918.2 F c (ρ * J) h_step_16697 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_23738) (by linarith))
  have hnum : ∀ l m, aux_sym_2211 ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((h_step_45970 l).2 F c (ρ * J) h_step_16697 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_6621 l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, aux_sym_4691, aux_sym_6395, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [aux_sym_398, aux_sym_398, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [aux_sym_398, ← h_step_7547, sub_self]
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
    · exact (hz l).trans (h_step_23322 _ (by linarith))
    · fin_cases i
      · exact h_step_2535.trans (h_step_23322 _ (by linarith))
      · exact h_step_51441.trans (h_step_23322 _ (by linarith))
      · show aux_sym_2211 (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((aux_sym_8186 F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (aux_le_lem_2234 aux_sym_8186 (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (aux_le_lem_2234 aux_sym_8186 (ζ * D) E).trans (mul_le_mul_of_nonneg_left h_step_51441 (Nat.cast_nonneg E))
        have h4 := h_step_23322 (a * k + E * cG) (by linarith)
        linarith
      · show aux_sym_2211 (w : 𝓞 F) ≤ C * J
        have := h_step_23322 (2 * W) (by linarith)
        linarith
    · show aux_sym_2211 (t b) ≤ C * J
      have := h_step_23322 (2 * W) (by linarith)
      linarith [h_step_37723 b]
    · cases s
      · show aux_sym_2211 (v b i) ≤ C * J
        have := h_step_23322 (2 * W) (by linarith)
        linarith [h_step_11949 b i]
      · exact (h_step_30578 b i).trans (h_step_23322 _ (by linarith))
  ·
    have := h_step_23322 W (by linarith)
    linarith
  ·
    intro b j
    show aux_sym_2211 (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * aux_sym_7133 F
    have := mul_le_mul_of_nonneg_right (show |aux_sym_8737| ≤ C by linarith) (show 0 ≤ aux_sym_7133 F by linarith)
    linarith [(aux_sym_7917 b j).1]
  ·
    show (d : ℝ) * aux_sym_2211 (ζ * D) ≤ aux_sym_17 (Algebra.norm ℤ (ζ * D)) + C * aux_sym_7133 F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * aux_sym_5273 * aux_sym_7133 F ≤ ((d : ℝ) + 1) * |aux_sym_5273| * aux_sym_7133 F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self aux_sym_5273) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |aux_sym_5273| ≤ C by linarith) (show 0 ≤ aux_sym_7133 F by linarith)
    linarith
  ·
    show aux_sym_2211 (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((aux_sym_8186 F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((aux_sym_8186 F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((aux_sym_8186 F).2 (ζ * D) D).1
    have h4 := det_le_of_matrix_lem_3 aux_sym_8186 (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg aux_sym_9923 h_step_35628.le) fun b j => h_step_30578 b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ det_continuous_of_matrix_lem * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [h_step_35676]
      linarith
    have aux_sym_10106 := h_step_23322 (cG + N * K + W + det_continuous_of_matrix_lem) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := mvpoly_le_of_finsupp_lem (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((h_step_3918.1 _ c).trans h_step_23738) (fun l => ((h_step_45970 l).1 _ c).trans (h_step_6621 l)) h_step_47546 q
      have h' : ((mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + aux_sym_9049 + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := coeff_le_of_mvpoly_lem_27 aux_sym_8186 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
