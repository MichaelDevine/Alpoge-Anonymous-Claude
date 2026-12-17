module
public import Proofs.WittVector.WittNumberFieldMvpoly23

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349

namespace AuxNs2822
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8466 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_2211 (-x) = aux_sym_2211 x := by
  unfold aux_sym_2211 house
  push_cast
  rw [map_neg, norm_neg]

theorem aux_sym_3995 (n : ℤ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold aux_sym_2211 aux_sym_17
  rw [h, house_intCast, Int.cast_abs]

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 (F := F) 1
  push_cast at h
  rw [h]
  simp [aux_sym_17]

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 (F := F) 0
  push_cast at h
  rw [h]
  simp [aux_sym_17]

theorem aux_le_lem_2234 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_lem_30658]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_1580 (x ^ n) x]

theorem aux_le_lem_8631 (n : ℤ) : 0 ≤ aux_sym_17 n := Real.log_nonneg (le_max_left _ _)

section AuxNs781
variable {R : Type} [CommRing R] {r : ℕ}

abbrev auxDef_2902 (r : ℕ) : Fin 2 → AuxNs4792 r := ![AuxNs4792.aux_sym_1845, AuxNs4792.aux_decl_84]

theorem aux_injective_lem_147 : Function.Injective (auxDef_2902 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem eq_of_mvpoly_lem_139 (G : MvPolynomial (Fin 2) R) : aux_sym_530 R r G = rename (auxDef_2902 r) G := by
  unfold aux_sym_530
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem aux_sym_5525 (G : MvPolynomial (Fin 2) R) (c : AuxNs4792 r →₀ ℕ) :
    (aux_sym_530 R r G).coeff c = 0 ∨ ∃ u, (aux_sym_530 R r G).coeff c = G.coeff u := by
  rw [eq_of_mvpoly_lem_139]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (auxDef_2902 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ aux_injective_lem_147 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_eq_zero_of_mvpoly_lem_2 (G : MvPolynomial (Fin 2) R) (c : AuxNs4792 r →₀ ℕ) (x : AuxNs4792 r)
    (hx : x ∉ Set.range (auxDef_2902 r)) (hc : c x ≠ 0) : (aux_sym_530 R r G).coeff c = 0 := by
  rw [eq_of_mvpoly_lem_139]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem aux_lem_12844 : (AuxNs4792.aux_sym_216 : AuxNs4792 r) ∉ Set.range (auxDef_2902 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem aux_lem_26664 : (AuxNs4792.aux_sym_5108 : AuxNs4792 r) ∉ Set.range (auxDef_2902 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem mvpoly_finsupp_of_finset_lem {ι : Type} (s : Finset ι) (f : ι → AuxNs4792 r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (AuxNs4792 r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end AuxNs781

theorem coeff_le_of_mvpoly_lem_11 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, aux_sym_2211 (G.coeff c) ≤ o) (c : AuxNs4792 r →₀ ℕ) : aux_sym_2211 ((aux_sym_530 (𝓞 F) r G).coeff c) ≤ o := by
  rcases aux_sym_5525 G c with h | ⟨u, h⟩
  · rw [h, aux_eq_zero_lem_513]
    exact ho
  · rw [h]
    exact hG u

theorem coeff_le_of_mvpoly_lem_26 {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, aux_sym_2211 (G.coeff c) ≤ o) (α : 𝓞 F) (m : AuxNs4792 r →₀ ℕ) (x : AuxNs4792 r)
    (hx : x ∉ Set.range (auxDef_2902 r)) (hm : m x ≠ 0) (c : AuxNs4792 r →₀ ℕ) :
    aux_sym_2211 ((C α * aux_sym_530 (𝓞 F) r G - monomial m 1).coeff c) ≤ aux_sym_2211 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_eq_zero_of_mvpoly_lem_2 G m x hx hm, mul_zero, zero_sub, aux_eq_lem_4033, aux_lem_30658]
    linarith [aux_le_lem_8466 α]
  · rw [sub_zero]
    linarith [aux_le_lem_1580 α ((aux_sym_530 (𝓞 F) r G).coeff c), coeff_le_of_mvpoly_lem_11 G ho hG c]

end AuxNs2822

open AuxNs2822 in
theorem aux_lem_16993 : AuxNs2822 := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : aux_sym_17 s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [aux_le_lem_8631 s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [aux_sym_282, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X AuxNs4792.aux_sym_216), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_lem_26 G ho hG _ _ AuxNs4792.aux_sym_216 aux_lem_12844 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := aux_le_lem_2234 (s₀ : 𝓞 F) r
      rw [aux_sym_3995] at this
      linarith
  · simp only [aux_sym_282, Matrix.cons_val_one]
    rw [mvpolyProdDef_17, mvpoly_finsupp_of_finset_lem, ← pow_one (X AuxNs4792.aux_sym_5108), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_lem_26 G ho hG _ _ AuxNs4792.aux_sym_5108 aux_lem_26664 ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [aux_sym_3995]
      linarith
  · simp only [aux_sym_282, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X AuxNs4792.zeta), ← pow_one (X AuxNs4792.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : AuxNs4792 r →₀ ℕ => m AuxNs4792.zeta) h2
      simp at this
    · rw [sub_zero, aux_lem_30658]
      linarith
    · rw [zero_sub, aux_eq_lem_4033, aux_sym_3995]
      linarith
    · rw [sub_zero, aux_eq_zero_lem_513]
      linarith
  · simp only [aux_sym_282, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvpolyProdDef_8, mvpoly_finsupp_of_finset_lem, ← pow_one (X AuxNs4792.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, aux_eq_lem_4033, aux_lem_30658, aux_eq_zero_lem_513] <;> linarith
  · simp only [aux_sym_282, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have aux_sym_1264 (p q : MvPolynomial (AuxNs4792 r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X AuxNs4792.aux_sym_1180), ← pow_one (X AuxNs4792.aux_sym_1845), ← pow_one (X AuxNs4792.aux_sym_2686),
      ← pow_one (X AuxNs4792.aux_decl_84), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, aux_sym_1264, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 aux_sym_10106 h7
    · have := congrArg (fun m : AuxNs4792 r →₀ ℕ => m AuxNs4792.aux_sym_1180) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : AuxNs4792 r →₀ ℕ => m AuxNs4792.aux_sym_1180) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : AuxNs4792 r →₀ ℕ => m AuxNs4792.aux_sym_1180) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, aux_lem_30658]
      linarith
    · have := congrArg (fun m : AuxNs4792 r →₀ ℕ => m AuxNs4792.aux_sym_2686) (h5.trans aux_sym_10106.symm)
      simp at this
    · rw [zero_add, sub_zero, aux_lem_30658]
      linarith
    · rw [add_zero, zero_sub, aux_eq_lem_4033, aux_sym_3995]
      linarith
    · rw [add_zero, sub_zero, aux_eq_zero_lem_513]
      linarith

end aux_sym_5167.AuxNs477
