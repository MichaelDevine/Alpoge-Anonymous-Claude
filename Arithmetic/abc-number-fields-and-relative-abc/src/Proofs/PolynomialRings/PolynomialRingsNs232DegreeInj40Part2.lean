import Proofs.PolynomialRings.PolynomialRingsNs232MvpolyPolyStruct156Part2
import Proofs.WittSubspace.WittSubspaceNs82WittSumLe1502

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open PlacedTensorLiouville MvPolynomial NumberField Arithmetic2.WittSubspaceNs70
open Arithmetic2.WittSubspaceNs82.PolynomialRingsNs928 (polynomial_rings_le_lem_316 combinatorics_graph_eq_lem_1380 witt_subspace_eq_zero_lem_246 log_height_eq_zero_lem_14 abs_le_lem_486)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace PolynomialRingsDegreeNs

section Degree
variable {R : Type} [CommRing R]

abbrev injDef_40 (r : ℕ) : Fin 2 → MvpolyPolyStruct418 r := ![.inl 0, .inl 1]

theorem mvpoly_poly_sum_prop_lem_10 (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (MvpolyPolyStruct418 r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem mvpoly_poly_tot_deg_le_lem_68 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem tot_deg_le_of_mvpoly_poly_lem_184 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvpolyPolyMvpolyDef_270 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (injDef_40 r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := WittSubspaceNs82.MatrixLinearNs2308.sum_le_lem_832 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_step_hyp_51420 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (injDef_40 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (MvpolyPolyStruct418 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_one]
    have hC : (C n₀ * rename (injDef_40 r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (MvpolyPolyStruct418 r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((mvpoly_poly_sum_prop_lem_10 r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (MvpolyPolyStruct418 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (MvpolyPolyStruct418 r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (mvpoly_poly_sum_prop_lem_10 r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)
    · exact (mvpoly_poly_tot_deg_le_lem_68 _ _).trans (by omega)

end Degree

section IsMvpolyPolyLtPred30
variable {R : Type} [CommRing R] {r : ℕ}

theorem mvpoly_poly_inj_lt_lem : Function.Injective (injDef_40 r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem coeff_exists_of_mvpoly_poly_lem_28 (G : MvPolynomial (Fin 2) R) (c : MvpolyPolyStruct418 r →₀ ℕ) :
    (rename (injDef_40 r) G).coeff c = 0 ∨ ∃ u, (rename (injDef_40 r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (injDef_40 r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ mvpoly_poly_inj_lt_lem G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_eq_zero_of_mvpoly_poly_lem_2 (G : MvPolynomial (Fin 2) R) (c : MvpolyPolyStruct418 r →₀ ℕ)
    (x : MvpolyPolyStruct418 r)
    (hx : x ∉ Set.range (injDef_40 r)) (hc : c x ≠ 0) :
        (rename (injDef_40 r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem polynomial_rings_prop_lem_1278 {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : MvpolyPolyStruct418 r) ∉ Set.range (injDef_40 r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem mvpoly_poly_sum_mem_lem_10 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem mvpoly_poly_sum_mem_lem_14 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end IsMvpolyPolyLtPred30

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem coeff_le_of_mvpoly_poly_lem_48 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, logHeightFinrankDef_2 (G.coeff c) ≤ o) (α : 𝓞 F) (m : MvpolyPolyStruct418 r →₀ ℕ) (x : MvpolyPolyStruct418 r)
    (hx : x ∉ Set.range (injDef_40 r)) (hm : m x ≠ 0) (c : MvpolyPolyStruct418 r →₀ ℕ) :
    logHeightFinrankDef_2 ((C α * rename (injDef_40 r) G - monomial m 1).coeff c) ≤ logHeightFinrankDef_2 α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_eq_zero_of_mvpoly_poly_lem_2 G m x hx hm, mul_zero, zero_sub, combinatorics_graph_eq_lem_1380, witt_subspace_eq_zero_lem_246]
    linarith [log_height_ne_zero_lem_4 α]
  · rw [sub_zero]
    refine (polynomial_rings_le_lem_316 _ _).trans (add_le_add le_rfl ?_)
    rcases coeff_exists_of_mvpoly_poly_lem_28 G c with h | ⟨u, h⟩
    · rw [h, log_height_eq_zero_lem_14]
      exact ho
    · rw [h]
      exact hG u

theorem mvpoly_poly_coeff_le_lem_132 (m₁ m₂ c : MvpolyPolyStruct418 r →₀ ℕ) :
    logHeightFinrankDef_2 ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (MvpolyPolyStruct418 r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [witt_subspace_eq_zero_lem_246, log_height_eq_zero_lem_14, combinatorics_graph_eq_lem_1380]

theorem mvpoly_poly_coeff_le_lem_50 {m₁ m₂ : MvpolyPolyStruct418 r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : MvpolyPolyStruct418 r →₀ ℕ) :
    logHeightFinrankDef_2 ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (MvpolyPolyStruct418 r) (𝓞 F)).coeff c) ≤
             logHeightFinrankDef_2 k := by
  have hk := log_height_ne_zero_lem_4 k
  have matrix_linear_le_lem_250 (p p' : MvPolynomial (MvpolyPolyStruct418 r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, matrix_linear_le_lem_250, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [witt_subspace_eq_zero_lem_246, log_height_eq_zero_lem_14, combinatorics_graph_eq_lem_1380]

theorem mvpoly_poly_coeff_le_lem_70 {x y z w : MvpolyPolyStruct418 r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : MvpolyPolyStruct418 r →₀ ℕ) :
    logHeightFinrankDef_2 ((X x * X y + X z * X w - C k : MvPolynomial (MvpolyPolyStruct418 r) (𝓞 F)).coeff c) ≤ logHeightFinrankDef_2 k := by
  simp only [mvpoly_poly_sum_mem_lem_10, monomial_mul_monomial, one_mul]
  refine mvpoly_poly_coeff_le_lem_50 (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end PolynomialRingsDegreeNs

open PolynomialRingsDegreeNs in
theorem abelianHeightsDef_400 : PolynomialRingsDegreeNs := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨tot_deg_le_of_mvpoly_poly_lem_184 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : logHeightFinrankDef_2 s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [log_height_ne_zero_lem_4 s₀]
  have hsr : logHeightFinrankDef_2 (s₀ ^ r) ≤ o := (abs_le_lem_486 s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : MvpolyPolyStruct418 r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_poly_lem_48 G ho hG' _ _ (Sum.inl 3)
        (polynomial_rings_prop_lem_1278 (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvpoly_poly_sum_mem_lem_14, ← pow_one (X (Sum.inl 6 : MvpolyPolyStruct418 r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (coeff_le_of_mvpoly_poly_lem_48 G ho hG' _ _ (Sum.inl 6)
        (polynomial_rings_prop_lem_1278 (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvpoly_poly_coeff_le_lem_70 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvpoly_poly_sum_mem_lem_14, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvpoly_poly_sum_mem_lem_10]
    exact (mvpoly_poly_coeff_le_lem_132 _ _ c).trans (by linarith)
  · simp only [mvpolyPolyMvpolyDef_270, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvpoly_poly_coeff_le_lem_70 (by simp) (by simp) M c).trans ?_
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232
