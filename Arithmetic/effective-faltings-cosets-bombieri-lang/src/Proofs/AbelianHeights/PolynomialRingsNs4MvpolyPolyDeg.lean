import Proofs.AbelianHeights.PolynomialRingsNs4PolynomialRingsLe

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4

open NumberField Height MvPolynomial Module

namespace AbelianHeightsNs498

variable {F : Type} [Field F]

theorem mvpoly_poly_deg_ne_zero_lem_4 (hM : CombinatoricsGraphNs564) {q : ℕ} (k : Fin q) (D : ℕ) : Finsupp.single k D ∈ IsPolynomialRingsLePred30 q D :=
  ((hM q D).1 _).2 (Finsupp.degree_single k D)

theorem artin_galois_ne_zero_lem_702 {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F)
    (hz : ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) {x : Fin q → F} (hx : x ≠ 0) :
    (fun a => eval x (f a)) ≠ 0 := by
  intro h
  apply hx
  have ht := hz (algebraMap F (AlgebraicClosure F) ∘ x) fun a => by
    have ha : eval x (f a) = 0 := congrFun h a
    rw [aeval_algebraMap_apply]
    simp [ha]
  funext k
  simpa using congrFun ht k

theorem abelian_heights_ne_zero_lem_316 (hM : CombinatoricsGraphNs564) {q D : ℕ} {x : Fin q → F} (hx : x ≠ 0) :
    (fun μ : IsPolynomialRingsLePred30 q D => eval x (monomial μ.1 (1 : F))) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  replace hk : x k ≠ 0 := hk
  intro h
  have h1 := congrFun h ⟨_, mvpoly_poly_deg_ne_zero_lem_4 hM k D⟩
  simp [eval_monomial] at h1
  exact hk h1.1

theorem supp_coeff_eq_of_mvpoly_poly_lem_10 {q : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin q) F) (s : Fin q →₀ ℕ) (a : ι)
    (ν : Fin q →₀ ℕ) :
    (monomial s 1 * f a).coeff ν = 0 ∨
      ∃ p : Σ i, (f i).support, (monomial s 1 * f a).coeff ν = (f p.1).coeff p.2 := by
  rw [coeff_monomial_mul']
  split_ifs
  · by_cases h : (f a).coeff (ν - s) = 0
    · left
      simp [h]
    · right
      exact ⟨⟨a, ⟨ν - s, mem_support_iff.mpr h⟩⟩, by simp⟩
  · left
    rfl

theorem mvpoly_poly_coeff_eq_lem_20 (hM : CombinatoricsGraphNs564) {q : ℕ} (k : Fin q) (D : ℕ) :
    (fun ν : IsPolynomialRingsLePred30 q D => (X k ^ D : MvPolynomial (Fin q) F).coeff ν.1) =
      Pi.single (⟨Finsupp.single k D, mvpoly_poly_deg_ne_zero_lem_4 hM k D⟩ : IsPolynomialRingsLePred30 q D) 1 := by
  classical
  funext ν
  rw [coeff_X_pow, Pi.single_apply]
  by_cases h : ν = ⟨Finsupp.single k D, mvpoly_poly_deg_ne_zero_lem_4 hM k D⟩
  · subst h
    simp
  · have h' : Finsupp.single k D ≠ ν.1 := fun h' => h (Subtype.ext h'.symm)
    simp [h, h']

theorem abelian_heights_le_lem_52 {q m : ℕ} (hq : 0 < q) (hm : 0 < m) : m ≤ IsFinrankNeZeroPred q m ∧ 2 ≤ IsFinrankNeZeroPred q m := by
  have h1 : m ≤ m ^ 2 ^ q := Nat.le_self_pow (by positivity) m
  have h2 : m ^ 2 ^ q ≤ q * m ^ 2 ^ q := Nat.le_mul_of_pos_left _ hq
  have h3 : 1 ≤ q * m ^ 2 ^ q := Nat.mul_pos hq (by positivity)
  unfold IsFinrankNeZeroPred
  omega

theorem abelian_heights_le_lem_6 {q m R : ℕ} (hq : 0 < q) (hm : 0 < m) (hR : R ≤ (IsFinrankNeZeroPred q m + 1) ^ (q - 1)) {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((R - 1 : ℕ) : ℝ) * c + 2 * d * (R : ℝ) ^ 2 + d * Real.log R ≤ abelianHeightsDef_808 q m * (c + d) := by
  set N := IsFinrankNeZeroPred q m + 1
  have hN : 3 ≤ N := by have := (abelian_heights_le_lem_52 hq hm).2; omega
  have deriv_coeff_nat_deg_le_lem_6 : N ^ (q - 1) ≤ N ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : R - 1 ≤ abelianHeightsDef_808 q m := by
    show R - 1 ≤ N ^ (2 * q)
    omega
  have h2 : 3 * R ^ 2 ≤ abelianHeightsDef_808 q m := by
    have hsq : R ^ 2 ≤ N ^ (2 * (q - 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left hR 2
    have h_eq_hyp_32 : 3 ≤ N ^ 2 := by nlinarith
    calc 3 * R ^ 2 ≤ N ^ 2 * N ^ (2 * (q - 1)) := Nat.mul_le_mul h_eq_hyp_32 hsq
      _ = abelianHeightsDef_808 q m := by
        unfold abelianHeightsDef_808
        rw [← pow_add]
        congr 1
        omega
  have diff_on_diff_exists_lem_8 : Real.log R ≤ (R : ℝ) ^ 2 := by
    have hl : Real.log R ≤ R := Real.log_le_self (Nat.cast_nonneg R)
    have h_le_hyp_668 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos R with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ R := by exact_mod_cast h
        nlinarith
    linarith
  have h_eq_hyp_8490 : ((R - 1 : ℕ) : ℝ) ≤ abelianHeightsDef_808 q m := by exact_mod_cast h1
  have h2' : 3 * (R : ℝ) ^ 2 ≤ abelianHeightsDef_808 q m := by exact_mod_cast h2
  nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_8490 hc, mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd,
    mul_le_mul_of_nonneg_left h2' hd]

end AbelianHeightsNs498

open AbelianHeightsNs498 in
theorem abelian_heights_le_lem_982 : AbelianHeightsNs498 := by
  intro hN hM h_step_hyp_60506 h_step_hyp_56042 h_step_hyp_23974 h_step_hyp_47036 h_step_hyp_34918 q m ι F _ _ _ f hf hz x
  classical
  have hc : 0 ≤ coeffHeight f := logHeight_nonneg _
  have h0 : 0 ≤ logHeight (fun a => eval x (f a)) + abelianHeightsDef_808 q m * (coeffHeight f + finrank ℚ F) := by
    have := logHeight_nonneg (fun a => eval x (f a))
    positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h0
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [logHeight_eq_zero_of_subsingleton x]
    simpa using h0
  by_cases hx : x = 0
  · subst hx
    rw [logHeight_zero]
    simpa using h0
  obtain ⟨h_step_hyp_43500, -⟩ := abelian_heights_le_lem_52 hq hm
  set E := IsFinrankNeZeroPred q m
  set R := (IsPolynomialRingsLePred30 q E).card
  set d := (finrank ℚ F : ℝ) with hd
  let e : IsPolynomialRingsLePred30 q (E - m) × ι → MvPolynomial (Fin q) F := fun p => monomial p.1.1 1 * f p.2
  have he : ∀ b, (e b).IsHomogeneous E := fun b => by
    have h1 : (monomial b.1.1 (1 : F)).IsHomogeneous (E - m) :=
      isHomogeneous_monomial _ (((hM q (E - m)).1 _).1 b.1.2)
    simpa [Nat.sub_add_cancel h_step_hyp_43500] using h1.mul (hf b.2)
  obtain ⟨IsCoreArithmeticExistsPred526, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_56042 F q E _ e he (h_step_hyp_60506 hN q m ι F f hq hf hz)
  set M := Matrix.of fun μ ν : IsPolynomialRingsLePred30 q E => (e (IsCoreArithmeticExistsPred526 μ)).coeff ν
  let w : IsPolynomialRingsLePred30 q E → F := fun μ => eval x (e (IsCoreArithmeticExistsPred526 μ))
  let A : Fin q × IsPolynomialRingsLePred30 q E → F := fun p => M.adjugate ⟨Finsupp.single p.1 E, mvpoly_poly_deg_ne_zero_lem_4 hM p.1 E⟩ p.2
  have coreArithmeticDef_2274 : M.det • x ^ E = fun k => ∑ μ, A (k, μ) * w μ := by
    funext k
    have h1 := congrArg (eval x) (h_step_hyp_23974 F q E _ e IsCoreArithmeticExistsPred526 he (X k ^ E) (isHomogeneous_X_pow _ _))
    simp only [map_mul, eval_C, map_pow, eval_X, map_sum] at h1
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, h1, mvpoly_poly_coeff_eq_lem_20 hM k E, Matrix.single_one_vecMul]
    rfl
  have matrixLinearDef_1242 : (E : ℝ) * logHeight x ≤ d * Real.log R + logHeight A + logHeight w := by
    rw [← logHeight_pow, ← logHeight_smul_eq_logHeight _ diff_det_eq_of_matrix_lem_6, coreArithmeticDef_2274, hd, ← totalWeight_eq_finrank]
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using logHeight_linearMap_apply_le A w
  have hA : logHeight A ≤ ((R - 1 : ℕ) : ℝ) * coeffHeight f + 2 * d * (R : ℝ) ^ 2 := by
    have h1 : logHeight A ≤ logHeight (fun p : IsPolynomialRingsLePred30 q E × IsPolynomialRingsLePred30 q E => M.adjugate p.1 p.2) :=
      logHeight_comp_le (fun p : Fin q × IsPolynomialRingsLePred30 q E => ((⟨Finsupp.single p.1 E, mvpoly_poly_deg_ne_zero_lem_4 hM p.1 E⟩ :
        IsPolynomialRingsLePred30 q E), p.2)) (fun p : IsPolynomialRingsLePred30 q E × IsPolynomialRingsLePred30 q E => M.adjugate p.1 p.2)
    have h2 := h_step_hyp_47036 F (IsPolynomialRingsLePred30 q E) (Σ a, (f a).support) M (fun p => (f p.1).coeff p.2)
      (fun μ ν => supp_coeff_eq_of_mvpoly_poly_lem_10 f (IsCoreArithmeticExistsPred526 μ).1.1 (IsCoreArithmeticExistsPred526 μ).2 ν.1) diff_det_eq_of_matrix_lem_6
    rw [Fintype.card_coe] at h2
    exact h1.trans h2
  have hw : logHeight w ≤ ((E - m : ℕ) : ℝ) * logHeight x + logHeight (fun a => eval x (f a)) := by
    have h1 : logHeight w ≤ logHeight (fun p : IsPolynomialRingsLePred30 q (E - m) × ι =>
        eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) := by
      have hcomp : w = (fun p : IsPolynomialRingsLePred30 q (E - m) × ι => eval x (monomial p.1.1 (1 : F)) * eval x (f p.2)) ∘ IsCoreArithmeticExistsPred526 :=
        funext fun μ => map_mul _ _ _
      rw [hcomp]
      exact logHeight_comp_le _ _
    rw [logHeight_fun_mul_eq (abelian_heights_ne_zero_lem_316 hM hx) (artin_galois_ne_zero_lem_702 f hz hx)] at h1
    linarith [h_step_hyp_34918 F q (E - m) x]
  have hconst := abelian_heights_le_lem_6 hq hm ((hM q E).2 hq) hc (Nat.cast_nonneg (finrank ℚ F))
  rw [Nat.cast_sub h_step_hyp_43500] at hw
  nlinarith

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs4
