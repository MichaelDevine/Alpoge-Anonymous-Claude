import Proofs.NumberField.NumberFieldMvpolyPoly129
import Proofs.WittVector.WittNumberFieldMvpolyLe12

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_4249 MvPolynomial NumberField aux_sym_5167.aux_sym_349
open aux_sym_5167.AuxNs477.AuxNs2822 (aux_le_lem_1580 aux_eq_lem_4033 aux_lem_30658 aux_eq_zero_lem_513 aux_le_lem_2234)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs3627

section Degree
variable {R : Type} [CommRing R]

abbrev auxDef_2902 (r : ℕ) : Fin 2 → auxDef_13814 r := ![.inl 0, .inl 1]

theorem mvpoly_sum_lem_19 (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (auxDef_13814 r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvpoly_le_lem_98 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem mvpoly_le_lem_176 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvpolyDef_215 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (auxDef_2902 r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := AuxNs477.AuxNs5583.sum_le_lem_246 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_step_45546 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvpolyDef_215, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (auxDef_2902 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (auxDef_13814 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvpolyDef_215, Matrix.cons_val_one]
    have hC : (C n₀ * rename (auxDef_2902 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (auxDef_13814 r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((mvpoly_sum_lem_19 r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvpolyDef_215, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)
  · simp only [mvpolyDef_215, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (auxDef_13814 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (auxDef_13814 r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (mvpoly_sum_lem_19 r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvpolyDef_215, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)
    · exact (mvpoly_le_lem_98 _ _).trans (by omega)

end Degree

section mvpolyDef_181
variable {R : Type} [CommRing R] {r : ℕ}

theorem aux_injective_lem_147 : Function.Injective (auxDef_2902 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem aux_sym_9915 (G : MvPolynomial (Fin 2) R) (c : auxDef_13814 r →₀ ℕ) :
    (rename (auxDef_2902 r) G).coeff c = 0 ∨ ∃ u, (rename (auxDef_2902 r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (auxDef_2902 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ aux_injective_lem_147 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_eq_zero_of_mvpoly_lem (G : MvPolynomial (Fin 2) R) (c : auxDef_13814 r →₀ ℕ)
    (x : auxDef_13814 r)
    (hx : x ∉ Set.range (auxDef_2902 r)) (hc : c x ≠ 0) :
        (rename (auxDef_2902 r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem aux_lem_20808 {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : auxDef_13814 r) ∉ Set.range (auxDef_2902 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem mvpoly_finsupp_lem_4 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem mvpoly_finsupp_of_finset_lem_2 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end mvpolyDef_181

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem coeff_le_of_mvpoly_lem_26 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, aux_sym_2211 (G.coeff c) ≤ o) (α : 𝓞 F) (m : auxDef_13814 r →₀ ℕ) (x : auxDef_13814 r)
    (hx : x ∉ Set.range (auxDef_2902 r)) (hm : m x ≠ 0) (c : auxDef_13814 r →₀ ℕ) :
    aux_sym_2211 ((C α * rename (auxDef_2902 r) G - monomial m 1).coeff c) ≤ aux_sym_2211 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_eq_zero_of_mvpoly_lem G m x hx hm, mul_zero, zero_sub, aux_eq_lem_4033, aux_lem_30658]
    linarith [aux_le_lem_8466 α]
  · rw [sub_zero]
    refine (aux_le_lem_1580 _ _).trans (add_le_add le_rfl ?_)
    rcases aux_sym_9915 G c with h | ⟨u, h⟩
    · rw [h, aux_eq_zero_lem_513]
      exact ho
    · rw [h]
      exact hG u

theorem mvpoly_coeff_le_lem_43 (m₁ m₂ c : auxDef_13814 r →₀ ℕ) :
    aux_sym_2211 ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (auxDef_13814 r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [aux_lem_30658, aux_eq_zero_lem_513, aux_eq_lem_4033]

theorem mvpoly_coeff_le_lem_17 {m₁ m₂ : auxDef_13814 r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : auxDef_13814 r →₀ ℕ) :
    aux_sym_2211 ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (auxDef_13814 r) (𝓞 F)).coeff c) ≤
             aux_sym_2211 k := by
  have hk := aux_le_lem_8466 k
  have aux_sym_1264 (p p' : MvPolynomial (auxDef_13814 r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, aux_sym_1264, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [aux_lem_30658, aux_eq_zero_lem_513, aux_eq_lem_4033]

theorem mvpoly_coeff_le_lem_26 {x y z w : auxDef_13814 r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : auxDef_13814 r →₀ ℕ) :
    aux_sym_2211 ((X x * X y + X z * X w - C k : MvPolynomial (auxDef_13814 r) (𝓞 F)).coeff c) ≤ aux_sym_2211 k := by
  simp only [mvpoly_finsupp_lem_4, monomial_mul_monomial, one_mul]
  refine mvpoly_coeff_le_lem_17 (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end AuxNs3627

open AuxNs3627 in
theorem aux_decl_676 : AuxNs3627 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨mvpoly_le_lem_176 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : aux_sym_2211 s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [aux_le_lem_8466 s₀]
  have hsr : aux_sym_2211 (s₀ ^ r) ≤ o := (aux_le_lem_2234 s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvpolyDef_215, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : auxDef_13814 r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_lem_26 G ho hG' _ _ (Sum.inl 3)
        (aux_lem_20808 (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvpolyDef_215, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvpoly_finsupp_of_finset_lem_2, ← pow_one (X (Sum.inl 6 : auxDef_13814 r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_lem_26 G ho hG' _ _ (Sum.inl 6)
        (aux_lem_20808 (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvpolyDef_215, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvpoly_coeff_le_lem_26 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvpolyDef_215, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvpoly_finsupp_of_finset_lem_2, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvpoly_finsupp_lem_4]
    exact (mvpoly_coeff_le_lem_43 _ _ c).trans (by linarith)
  · simp only [mvpolyDef_215, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvpoly_coeff_le_lem_26 (by simp) (by simp) M c).trans ?_
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781
