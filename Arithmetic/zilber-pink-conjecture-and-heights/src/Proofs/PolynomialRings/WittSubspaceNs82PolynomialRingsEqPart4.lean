import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

private theorem polynomial_rings_eq_zero_lem_410 : house (((0 : 𝓞 F)) : F) = 0 := by
  have h := house_intCast (K := F) 0
  simp only [Int.cast_zero, abs_zero] at h
  simpa using h

private def IsMvpolyPolySuppLePred4 (P : MvPolynomial (Fin 2) (𝓞 F)) : ℝ :=
  ∑ m ∈ P.support, house ((P.coeff m : 𝓞 F) : F)

private theorem mvpoly_poly_supp_le_lem_44 (P : MvPolynomial (Fin 2) (𝓞 F)) : 0 ≤ IsMvpolyPolySuppLePred4 P :=
  Finset.sum_nonneg fun _ _ => house_nonneg _

private theorem coeff_sum_mem_of_mvpoly_poly_lem_52 (P : MvPolynomial (Fin 2) (𝓞 F)) {s : Finset (Fin 2 →₀ ℕ)}
    (hs : P.support ⊆ s) : IsMvpolyPolySuppLePred4 P = ∑ m ∈ s, house ((P.coeff m : 𝓞 F) : F) := by
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  exact polynomial_rings_eq_zero_lem_410

private theorem coeff_le_of_mvpoly_poly_lem_24 (P : MvPolynomial (Fin 2) (𝓞 F)) (m : Fin 2 →₀ ℕ) :
    house ((P.coeff m : 𝓞 F) : F) ≤ IsMvpolyPolySuppLePred4 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun m => house ((P.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg _) hm
  · rw [notMem_support_iff.mp hm, polynomial_rings_eq_zero_lem_410]
    exact mvpoly_poly_supp_le_lem_44 P

private theorem polynomial_rings_le_of_mvpoly_poly_lem_38 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred4 (P + Q) ≤ IsMvpolyPolySuppLePred4 P + IsMvpolyPolySuppLePred4 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_52 (P + Q) (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_52 P Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_52 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from rfl]
  push_cast
  exact house_add_le _ _

private theorem sum_le_of_mvpoly_poly_lem_44 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred4 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred4 (P i) :=
  Finset.le_sum_of_subadditive IsMvpolyPolySuppLePred4 (by simp [IsMvpolyPolySuppLePred4]) polynomial_rings_le_of_mvpoly_poly_lem_38 s P

private theorem polynomial_rings_le_lem_1172 (d : Fin 2 →₀ ℕ) (c : 𝓞 F) :
    IsMvpolyPolySuppLePred4 (monomial d c) ≤ house ((c : 𝓞 F) : F) := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_52 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem polynomial_rings_le_of_mvpoly_poly_lem_82 (P Q : MvPolynomial (Fin 2) (𝓞 F)) :
    IsMvpolyPolySuppLePred4 (P * Q) ≤ IsMvpolyPolySuppLePred4 P * IsMvpolyPolySuppLePred4 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : IsMvpolyPolySuppLePred4 P * IsMvpolyPolySuppLePred4 Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      house ((P.coeff a : 𝓞 F) : F) * house ((Q.coeff b : 𝓞 F) : F) := by
    unfold IsMvpolyPolySuppLePred4
    exact Finset.sum_mul_sum _ _ _ _
  rw [h, e]
  refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (polynomial_rings_le_lem_1172 _ _).trans ?_
  push_cast
  exact house_mul_le _ _

private theorem mvpoly_poly_le_lem_268 : IsMvpolyPolySuppLePred4 (1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (polynomial_rings_le_lem_1172 0 1).trans ?_
  have h : (((1 : 𝓞 F) : F)) = ((1 : ℤ) : F) := by push_cast; rfl
  rw [h, house_intCast]
  simp

private theorem polynomial_rings_le_of_mvpoly_poly_lem_54 (P : MvPolynomial (Fin 2) (𝓞 F)) (n : ℕ) :
    IsMvpolyPolySuppLePred4 (P ^ n) ≤ IsMvpolyPolySuppLePred4 P ^ n := by
  induction n with
  | zero => simpa using mvpoly_poly_le_lem_268
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans
      (mul_le_mul_of_nonneg_right ih (mvpoly_poly_supp_le_lem_44 P))

private theorem abs_eq_lem_334 (n : ℤ) : house ((n : 𝓞 F) : F) = |(n : ℝ)| := by
  have h : ((n : 𝓞 F) : F) = ((n : ℤ) : F) := by simp
  rw [h, house_intCast]
  push_cast
  rfl

private theorem mvpoly_poly_le_lem_2 : IsMvpolyPolySuppLePred4 (X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ 1 := by
  refine (polynomial_rings_le_lem_1172 _ 1).trans ?_
  have := abs_eq_lem_334 (F := F) 1
  push_cast at this
  simp [this]

private theorem mvpoly_poly_le_lem_310 (j : ℕ) :
    IsMvpolyPolySuppLePred4 (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) ≤ j + 1 := by
  have h : (X 0 - C (j : 𝓞 F) * X 1 : MvPolynomial (Fin 2) (𝓞 F)) =
      monomial (Finsupp.single 0 1) ((1 : ℤ) : 𝓞 F) + monomial (Finsupp.single 1 1) ((-(j : ℤ) : ℤ) : 𝓞 F) := by
    rw [sub_eq_add_neg, C_mul_X_eq_monomial, ← map_neg]
    push_cast
    rfl
  rw [h]
  refine (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
  refine (add_le_add (polynomial_rings_le_lem_1172 _ _) (polynomial_rings_le_lem_1172 _ _)).trans ?_
  rw [abs_eq_lem_334, abs_eq_lem_334]
  push_cast
  rw [abs_neg, Nat.abs_cast]
  simp [add_comm]

omit [NumberField F] in
private theorem poly_supp_coeff_mem_lem_2 (j : 𝓞 F) (G : MvPolynomial (Fin 2) (𝓞 F)) :
    wittSubspaceDef_454 j G = ∑ d ∈ G.support, C (G.coeff d) * ((X 0 - C j * X 1) ^ d 0 * X 1 ^ d 1) := by
  rw [wittSubspaceDef_454, aeval_def, eval₂_eq']
  simp [Fin.prod_univ_two, algebraMap_eq]

omit [NumberField F] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_964 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG (mem_support_iff.mp hd)

omit [NumberField F] in
private theorem card_supp_le_of_mvpoly_poly_lem_30 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} (hG : G.IsHomogeneous q) :
    G.support.card ≤ q + 1 := by
  calc G.support.card ≤ (Finset.range (q + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun d => d 0) (fun d hd => ?_) (fun d hd e he hde => ?_)
        · have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hG hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_964 hG hd
          have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_964 hG he
          simp only at hde
          ext i
          fin_cases i
          · exact hde
          · simp only [Fin.mk_one, Fin.isValue]
            omega
    _ = q + 1 := Finset.card_range _

private theorem exp_le_of_log_lem_26 (c : 𝓞 F) {B : ℝ} (h : logHeightFinrankDef_2 c ≤ B) : house ((c : 𝓞 F) : F) ≤ Real.exp B := by
  have e : max 1 (house ((c : 𝓞 F) : F)) = Real.exp (logHeightFinrankDef_2 c) := by
    unfold logHeightFinrankDef_2
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc house ((c : 𝓞 F) : F) ≤ max 1 (house ((c : 𝓞 F) : F)) := le_max_right _ _
    _ = Real.exp (logHeightFinrankDef_2 c) := e
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem exp_le_of_mvpoly_poly_lem_6 {q : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (j : ℕ)
    (hG : G.IsHomogeneous q) (hc : ∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ B) :
    IsMvpolyPolySuppLePred4 (wittSubspaceDef_454 (j : 𝓞 F) G) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) := by
  rw [poly_supp_coeff_mem_lem_2]
  refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans ?_
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_abs_hyp_36 : ∀ d ∈ G.support, IsMvpolyPolySuppLePred4 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1)) ≤
      Real.exp B * ((j : ℝ) + 1) ^ q := by
    intro d hd
    have hq : d 0 ≤ q := by have := polynomial_rings_eq_of_mvpoly_poly_lem_964 hG hd; omega
    calc _ ≤ IsMvpolyPolySuppLePred4 (C (G.coeff d)) * IsMvpolyPolySuppLePred4 ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1) :=
          polynomial_rings_le_of_mvpoly_poly_lem_82 _ _
      _ ≤ Real.exp B * (((j : ℝ) + 1) ^ d 0 * 1) := by
          apply mul_le_mul ?_ ?_ (mvpoly_poly_supp_le_lem_44 _) (Real.exp_pos _).le
          · rw [C_apply]
            exact (polynomial_rings_le_lem_1172 0 _).trans (exp_le_of_log_lem_26 _ (hc d))
          · refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul ?_ ?_ (mvpoly_poly_supp_le_lem_44 _) (by positivity))
            · exact (polynomial_rings_le_of_mvpoly_poly_lem_54 _ _).trans (pow_le_pow_left₀ (mvpoly_poly_supp_le_lem_44 _) (mvpoly_poly_le_lem_310 j) _)
            · exact (polynomial_rings_le_of_mvpoly_poly_lem_54 _ _).trans (pow_le_one₀ (mvpoly_poly_supp_le_lem_44 _) mvpoly_poly_le_lem_2)
      _ ≤ Real.exp B * ((j : ℝ) + 1) ^ q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj hq) (Real.exp_pos _).le
  calc ∑ d ∈ G.support, IsMvpolyPolySuppLePred4 (C (G.coeff d) * ((X 0 - C (j : 𝓞 F) * X 1) ^ d 0 * X 1 ^ d 1))
        ≤ ∑ _d ∈ G.support, Real.exp B * ((j : ℝ) + 1) ^ q := Finset.sum_le_sum h_abs_hyp_36
    _ = G.support.card * (Real.exp B * ((j : ℝ) + 1) ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 hG) (by positivity)

theorem polynomial_rings_le_lem_1496 : MvpolyPolyLogStruct8 := by
  intro F _ _ q G B j hG hB hc i
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hq : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  have val_fld_5822 : (1 : ℝ) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB) (one_le_pow₀ hj))
  have h_step_hyp_7268 : house ((((wittSubspaceDef_454 (j : 𝓞 F) G).coeff i : 𝓞 F)) : F) ≤ (q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q) :=
    (coeff_le_of_mvpoly_poly_lem_24 _ _).trans (exp_le_of_mvpoly_poly_lem_6 j hG hc)
  have diff_on_diff_exists_lem_8 : logHeightFinrankDef_2 ((wittSubspaceDef_454 (j : 𝓞 F) G).coeff i) ≤ Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) := by
    unfold logHeightFinrankDef_2
    exact Real.log_le_log (by positivity) (max_le val_fld_5822 h_step_hyp_7268)
  have e : Real.log ((q + 1) * (Real.exp B * ((j : ℝ) + 1) ^ q)) =
      Real.log ((q : ℝ) + 1) + (B + q * Real.log ((j : ℝ) + 1)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow]
  have h2 : Real.log ((j : ℝ) + 1) ≤ Real.log (2 * ((j : ℝ) + 1)) := Real.log_le_log (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  linarith

end Arithmetic2.WittSubspaceNs82
