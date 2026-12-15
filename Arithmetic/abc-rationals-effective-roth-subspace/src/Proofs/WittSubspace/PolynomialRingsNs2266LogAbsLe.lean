import Proofs.PolynomialRings.RothPolynomialRings994Part2
import Proofs.PolynomialRings.PolynomialRingsNs2266SuppLeMvpoly

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs2266
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace Liouville

theorem log_abs_le_lem_98 (u v : ℤ) : Arithmetic2.artinGaloisDef (u * v) ≤ Arithmetic2.artinGaloisDef u + Arithmetic2.artinGaloisDef v := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  have h1 : (1 : ℝ) ≤ max 1 |(u : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(v : ℝ)| := le_max_left _ _
  have h3 : |(u : ℝ)| ≤ max 1 |(u : ℝ)| := le_max_right _ _
  have h4 : |(v : ℝ)| ≤ max 1 |(v : ℝ)| := le_max_right _ _
  apply max_le
  · nlinarith
  · exact mul_le_mul h3 h4 (abs_nonneg _) (by linarith)

theorem log_abs_le_lem_58 {c : ℤ} (h : c ≠ 0) : Arithmetic2.artinGaloisDef c = Real.log |(c : ℝ)| := by
  unfold Arithmetic2.artinGaloisDef
  rw [max_eq_right]
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs h

theorem log_eq_zero_of_abs_lem {c : ℤ} (h : |c| ≤ 1) : Arithmetic2.artinGaloisDef c = 0 := by
  unfold Arithmetic2.artinGaloisDef
  rw [max_eq_left (by rw [← Int.cast_abs]; exact_mod_cast h), Real.log_one]

theorem log_abs_le_lem_86 {c : ℤ} {R : ℝ} (h1 : 1 ≤ R)
    (h : |(c : ℝ)| ≤ R) : Arithmetic2.artinGaloisDef c ≤ Real.log R :=
  Real.log_le_log (by positivity) (max_le h1 h)

theorem log_le_of_abs_lem_10 {c : ℤ} {X : ℝ} {e : ℕ} (hX : 1 ≤ X) (h : |(c : ℝ)| ≤ X ^ e) :
    Arithmetic2.artinGaloisDef c ≤ e * Real.log X := by
  rw [← Real.log_pow]
  exact log_abs_le_lem_86 (one_le_pow₀ hX) h

theorem mvpoly_poly_coeff_le_lem_76 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ PolynomialRingsNs2010 Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem supp_coeff_le_of_mvpoly_poly_lem_18 (Φ : MvPolynomial (Fin 2) ℤ)
    (d : Fin 2 →₀ ℕ) : |(Φ.coeff d : ℝ)| ≤ PolynomialRingsNs2010 Φ := by
  by_cases hd : d ∈ Φ.support
  · exact Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hd
  · have h0 : Φ.coeff d = 0 := by
      by_contra h
      exact hd (MvPolynomial.mem_support_iff.2 h)
    rw [h0, Int.cast_zero, abs_zero]
    exact mvpoly_poly_coeff_le_lem_76 Φ

theorem coeff_abs_le_of_mvpoly_poly_lem_12 (Φ : MvPolynomial (Fin 2) ℤ) (d : Fin 3 →₀ ℕ) :
    |((rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff d : ℝ)| ≤ PolynomialRingsNs2010 Φ := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain Fin.castSucc = d
  · obtain ⟨u, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective 2)]
    exact supp_coeff_le_of_mvpoly_poly_lem_18 Φ u
  · push_neg at h
    rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), Int.cast_zero,
        abs_zero]
    exact mvpoly_poly_coeff_le_lem_76 Φ

theorem coeff_eq_zero_of_mvpoly_poly_lem_60 (Φ : MvPolynomial (Fin 2) ℤ) :
    (rename (Fin.castSucc : Fin 2 → Fin 3) Φ).coeff (Finsupp.single 2 1) = 0 := by
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  have h2 : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) hu
  simp only [Finsupp.mapDomain_notin_range _ _ h2, Finsupp.single_eq_same] at this
  exact absurd this (by decide)

theorem coeff_abs_le_of_mvpoly_poly_lem (Φ : MvPolynomial (Fin 2) ℤ) (hL : 1 ≤ PolynomialRingsNs2010 Φ) (d : Fin 3 →₀ ℕ)
    (j : Unit) :
    |((mvpolyPolyMvpolyDef_88 Φ j).coeff d : ℝ)| ≤ PolynomialRingsNs2010 Φ := by
  simp only [mvpolyPolyMvpolyDef_88, MvPolynomial.coeff_sub, MvPolynomial.coeff_X']
  split_ifs with h
  · subst h
    rw [coeff_eq_zero_of_mvpoly_poly_lem_60, sub_zero, Int.cast_one, abs_one]
    exact hL
  · rw [zero_sub, Int.cast_neg, abs_neg]
    exact coeff_abs_le_of_mvpoly_poly_lem_12 Φ d

theorem polynomial_rings_eq_lem_4604 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (h : IsWeightedHomogeneous (wt a b) Φ δ)
    {d : Fin 2 →₀ ℕ} (hd : Φ.coeff d ≠ 0) : d 0 * a + d 1 * b = δ := by
  have hw := h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  simpa [Fin.sum_univ_two, wt] using hw

theorem tot_deg_le_of_mvpoly_poly_lem_298 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (ha : 0 < a)
    (hb : 0 < b) (h : IsWeightedHomogeneous (wt a b) Φ δ) : Φ.totalDegree ≤ δ := by
  unfold totalDegree
  apply Finset.sup_le
  intro d hd
  have hw := polynomial_rings_eq_lem_4604 h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  nlinarith

theorem tot_deg_le_of_mvpoly_poly_lem_26 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 1 ≤ δ) (h : IsWeightedHomogeneous (wt a b) Φ δ) (j : Unit) :
        (mvpolyPolyMvpolyDef_88 Φ j).totalDegree ≤ δ := by
  unfold mvpolyPolyMvpolyDef_88
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]
    exact hδ
  · exact (totalDegree_rename_le _ _).trans (tot_deg_le_of_mvpoly_poly_lem_298 ha hb h)

theorem witt_subspace_dvd_of_mvpoly_poly_lem_6 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (y : ℤ) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y ≠ 0) :
    ∃ j : ℕ, j * b = δ ∧ y ^ j ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y := by
  have he : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y = ∑ d ∈ Φ.support, Φ.coeff d * (0 ^ d 0 * y ^ d 1) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_288, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have core_arithmetic_exists_lem_828 : d 0 = 0 := by
    by_contra h0
    rw [zero_pow h0, zero_mul, mul_zero] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  have hw := polynomial_rings_eq_lem_4604 h (MvPolynomial.mem_support_iff.1 hd)
  rw [core_arithmetic_exists_lem_828, zero_mul, zero_add] at hw
  refine ⟨d 1, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := polynomial_rings_eq_lem_4604 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 0 = 0
  · rw [h0, zero_mul, zero_add] at hw'
    have h1 : d' 1 = d 1 := Nat.eq_of_mul_eq_mul_right hb (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, one_mul]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, zero_mul, mul_zero]
    exact dvd_zero _

theorem witt_subspace_dvd_of_mvpoly_poly_lem_4 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) (x : ℤ) (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0 ≠ 0) :
    ∃ j : ℕ, j * a = δ ∧ x ^ j ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0 := by
  have he : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0 = ∑ d ∈ Φ.support, Φ.coeff d * (x ^ d 0 * 0 ^ d 1) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_288, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_two]
    rfl
  rw [he] at hm ⊢
  obtain ⟨d, hd, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have core_arithmetic_eq_lem_3242 : d 1 = 0 := by
    by_contra h0
    rw [zero_pow h0, mul_zero, mul_zero] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  have hw := polynomial_rings_eq_lem_4604 h (MvPolynomial.mem_support_iff.1 hd)
  rw [core_arithmetic_eq_lem_3242, zero_mul, add_zero] at hw
  refine ⟨d 0, hw, Finset.dvd_sum fun d' hd' => ?_⟩
  have hw' := polynomial_rings_eq_lem_4604 h (MvPolynomial.mem_support_iff.1 hd')
  by_cases h0 : d' 1 = 0
  · rw [h0, zero_mul, add_zero] at hw'
    have h1 : d' 0 = d 0 := Nat.eq_of_mul_eq_mul_right ha (hw'.trans hw.symm)
    rw [h0, h1, pow_zero, mul_one]
    exact dvd_mul_left _ _
  · rw [zero_pow h0, mul_zero, mul_zero]
    exact dvd_zero _

theorem abs_le_lem_426 (a b : ℕ) (x y : ℤ) : 0 ≤ abelianHeightsDef_156 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_le_lem_556 {a : ℕ} (b : ℕ) (ha : 0 < a) (x y : ℤ) : |(x : ℝ)| ≤ abelianHeightsDef_156 a b x y ^ a := by
  calc |(x : ℝ)| = (|(x : ℝ)| ^ ((1 : ℝ) / a)) ^ a := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
    _ ≤ abelianHeightsDef_156 a b x y ^ a := by
        gcongr
        exact le_max_left _ _

theorem abs_le_lem_852 (a : ℕ) {b : ℕ} (hb : 0 < b)
    (x y : ℤ) : |(y : ℝ)| ≤ abelianHeightsDef_156 a b x y ^ b := by
  calc |(y : ℝ)| = (|(y : ℝ)| ^ ((1 : ℝ) / b)) ^ b := by
        rw [one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']
    _ ≤ abelianHeightsDef_156 a b x y ^ b := by
        gcongr
        exact le_max_right _ _

theorem abs_le_of_mvpoly_poly_lem_4 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {y : ℤ} (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y ≠ 0) :
    abelianHeightsDef_156 a b 0 y ^ (δ : ℝ) ≤ |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := witt_subspace_dvd_of_mvpoly_poly_lem_6 hb h y hm
  have hX : abelianHeightsDef_156 a b 0 y = |(y : ℝ)| ^ ((1 : ℝ) / b) := by
    unfold abelianHeightsDef_156
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 ha.ne'))]
    exact max_eq_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |y ^ j| ≤ |polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have matrix_linear_eq_lem_5150 : (1 : ℝ) / b * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), matrix_linear_eq_lem_5150, Real.rpow_natCast]
  have h2 : ((|y ^ j| : ℤ) : ℝ) ≤ ((|polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ 0 y| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem abs_le_of_mvpoly_poly_lem_6 {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : 0 < a)
    (hb : 0 < b)
    (h : IsWeightedHomogeneous (wt a b) Φ δ) {x : ℤ} (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0 ≠ 0) :
    abelianHeightsDef_156 a b x 0 ^ (δ : ℝ) ≤ |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0 : ℝ)| := by
  obtain ⟨j, hj, hdvd⟩ := witt_subspace_dvd_of_mvpoly_poly_lem_4 ha h x hm
  have hX : abelianHeightsDef_156 a b x 0 = |(x : ℝ)| ^ ((1 : ℝ) / a) := by
    unfold abelianHeightsDef_156
    rw [Int.cast_zero, abs_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 hb.ne'))]
    exact max_eq_left (Real.rpow_nonneg (abs_nonneg _) _)
  have hle : |x ^ j| ≤ |polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0| := Int.le_of_dvd (abs_pos.2 hm) ((abs_dvd_abs _ _).2 hdvd)
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have matrix_linear_eq_lem_5150 : (1 : ℝ) / a * (δ : ℝ) = j := by
    rw [← hj]
    push_cast
    field_simp
  rw [hX, ← Real.rpow_mul (abs_nonneg _), matrix_linear_eq_lem_5150, Real.rpow_natCast]
  have h2 : ((|x ^ j| : ℤ) : ℝ) ≤ ((|polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x 0| : ℤ) : ℝ) := by exact_mod_cast hle
  push_cast at h2
  rwa [abs_pow] at h2

theorem witt_subspace_prop_of_mvpoly_poly_lem_166 {a b δ k K J₀ Q : ℕ} {e μ β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h_eq_hyp_6070 : a + b < δ)
    (h_le_hyp_6670 : δ ≤ k) (h_le_hyp_4358 : K ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (h_step_hyp_61022 : (δ : ℝ) * μ ≤ a * K + e)
    (val_fld_2332 : e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (mvpolyPolySqrtDef a b δ + β))
    (hN : IsMvpolyPolyLogExistsPred a b δ k K e μ) (hC : PolynomialRingsNs32 (Fin 3) Unit Unit 2 1 k J₀ Q)
    {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Data2 a b δ Φ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y ≠ 0) (val_fld_5668 : 1 ≤ PolynomialRingsNs2010 Φ) (h_lt_hyp_1466 : (J₀ : ℝ) + 1 ≤ Real.log (abelianHeightsDef_156 a b x y))
    (hQ : (Q : ℝ) * Real.log (PolynomialRingsNs2010 Φ) ≤ Real.log (abelianHeightsDef_156 a b x y))
    (h_le_hyp_13994 : 1 + Real.log (PolynomialRingsNs2010 Φ) ≤ Real.log (abelianHeightsDef_156 a b x y))
    (i : Fin 2) (hai : a ≤ wt a b i) (hib : wt a b i ≤ b)
    (core_arithmetic_eq_lem_15176 : |((![x, y] i : ℤ) : ℝ)| = abelianHeightsDef_156 a b x y ^ (wt a b i))
    (h_eq_hyp_2828 : |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y : ℝ)| ≤ abelianHeightsDef_156 a b x y ^ ((δ : ℝ) - mvpolyPolySqrtDef a b δ - β)) : False := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨X, h_mem_hyp_2866⟩ : ∃ X, X = abelianHeightsDef_156 a b x y := ⟨_, rfl⟩
  have h_step_hyp_58126 : |(x : ℝ)| ≤ X ^ a := h_mem_hyp_2866 ▸ abs_le_lem_556 b ha x y
  have h_step_hyp_50516 : |(y : ℝ)| ≤ X ^ b := h_mem_hyp_2866 ▸ abs_le_lem_852 a hb x y
  have h_step_hyp_61424 : 0 ≤ X := h_mem_hyp_2866 ▸ abs_le_lem_426 a b x y
  rw [← h_mem_hyp_2866] at h_lt_hyp_1466 hQ h_le_hyp_13994 core_arithmetic_eq_lem_15176 h_eq_hyp_2828
  obtain ⟨val_fld_4726, h_step_hyp_2474⟩ : ∃ val_fld_4726, val_fld_4726 = Real.log X := ⟨_, rfl⟩
  rw [← h_step_hyp_2474] at h_lt_hyp_1466 hQ h_le_hyp_13994
  have h_ne_hyp_426 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_le_hyp_3632 : 1 ≤ val_fld_4726 := by linarith
  have h_le_hyp_390 : 0 ≤ val_fld_4726 := by linarith
  have h_norm_lt_hyp_42 : 0 < X := by
    rcases h_step_hyp_61424.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_step_hyp_2474
      linarith
  have hX1 : 1 ≤ X := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_norm_lt_hyp_42.le hc.le
    linarith
  have h_log_le_hyp_264 : 0 ≤ Real.log (PolynomialRingsNs2010 Φ) := Real.log_nonneg val_fld_5668
  have h_le_hyp_6350 : Arithmetic2.artinGaloisDef x ≤ a * val_fld_4726 := h_step_hyp_2474 ▸ log_le_of_abs_lem_10 hX1 h_step_hyp_58126
  have h_le_hyp_14436 : Arithmetic2.artinGaloisDef y ≤ b * val_fld_4726 := h_step_hyp_2474 ▸ log_le_of_abs_lem_10 hX1 h_step_hyp_50516
  have h_lt_hyp_344 : 0 < |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have h_le_hyp_8318 : 0 ≤ mvpolyPolySqrtDef a b δ := Real.sqrt_nonneg _
  have h_step_hyp_45270 : |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y : ℝ)| ≤ X ^ δ := by
    rw [← Real.rpow_natCast]
    exact h_eq_hyp_2828.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have h_step_hyp_29872 : Arithmetic2.artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y) ≤ δ * val_fld_4726 := h_step_hyp_2474 ▸ log_le_of_abs_lem_10 hX1 h_step_hyp_45270
  have h_log_le_hyp_546 : Arithmetic2.artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y) ≤ ((δ : ℝ) - mvpolyPolySqrtDef a b δ - β) * val_fld_4726 := by
    rw [log_abs_le_lem_58 hm, h_step_hyp_2474, ← Real.log_rpow h_norm_lt_hyp_42]
    exact Real.log_le_log h_lt_hyp_344 h_eq_hyp_2828
  obtain ⟨B, h_step_hyp_16512⟩ : ∃ B : ℝ, B = ((max δ b : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_16512] at val_fld_2332
  have h_le_hyp_5360 : (δ : ℝ) ≤ B := by rw [h_step_hyp_16512]; exact_mod_cast le_max_left δ b
  have h_step_hyp_18248 : (b : ℝ) ≤ B := by rw [h_step_hyp_16512]; exact_mod_cast le_max_right δ b
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h_abs_le_hyp_62 : (3 : ℝ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
  obtain ⟨J, h_disjoint_hyp_26⟩ : ∃ J : ℝ, J = 4 * B * val_fld_4726 := ⟨_, rfl⟩
  have hB0 : 0 < B := by linarith
  have h_lt_hyp_600 : 0 < J := by rw [h_disjoint_hyp_26]; exact mul_pos (mul_pos (by norm_num) hB0) (by linarith)
  have h_ideal_ne_zero_hyp : J ≠ 0 := h_lt_hyp_600.ne'
  have h_le_hyp_5514 : 3 * val_fld_4726 ≤ J := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * B - 3) h_le_hyp_390
    rw [h_disjoint_hyp_26]
    linarith
  obtain ⟨s, artin_galois_eq_lem_3870⟩ : ∃ s : ℝ, s = val_fld_4726 / J := ⟨_, rfl⟩
  obtain ⟨τ, h_step_hyp_3828⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => Arithmetic2.artinGaloisDef (matrixMatrixDef_34 Φ x y l) / J := ⟨_, rfl⟩
  obtain ⟨γ, h_step_hyp_43054⟩ : ∃ γ : ℝ, γ = s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ := ⟨_, rfl⟩
  have h_le_hyp_5314 : s * J = val_fld_4726 := by rw [artin_galois_eq_lem_3870, div_mul_cancel₀ _ h_ideal_ne_zero_hyp]
  have h_step_hyp_53892 : ∀ l, τ l * J = Arithmetic2.artinGaloisDef (matrixMatrixDef_34 Φ x y l) := fun l => by rw [h_step_hyp_3828, div_mul_cancel₀ _ h_ideal_ne_zero_hyp]
  have h_step_hyp_21172 : matrixMatrixDef_34 Φ x y 0 = x := rfl
  have matrix_linear_eq_lem_13028 : matrixMatrixDef_34 Φ x y 1 = y := rfl
  have hz2 : matrixMatrixDef_34 Φ x y 2 = polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y := rfl
  have hzb : ∀ l, Arithmetic2.artinGaloisDef (matrixMatrixDef_34 Φ x y l) ≤ B * val_fld_4726 := by
    intro l
    fin_cases l
    · exact h_le_hyp_6350.trans (mul_le_mul_of_nonneg_right (hab'.trans h_step_hyp_18248) h_le_hyp_390)
    · exact h_le_hyp_14436.trans (mul_le_mul_of_nonneg_right h_step_hyp_18248 h_le_hyp_390)
    · exact h_step_hyp_29872.trans (mul_le_mul_of_nonneg_right h_le_hyp_5360 h_le_hyp_390)
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_hyp_3828]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_600.le
  obtain ⟨D, hD0, h_discr_eq_hyp_4, h_eq_hyp_3928⟩ := hN Φ hΦ
  have abs_sum_le_lem_246 : (![x, y] i : ℤ) ≠ 0 := by fin_cases i <;> assumption
  obtain ⟨σ, hσ, h_step_hyp_22064⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * (![x, y] i : ℤ) = |(![x, y] i : ℤ)| := by
    rcases lt_or_gt_of_ne abs_sum_le_lem_246 with h | h
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by rw [abs_of_pos h]; ring⟩
  have hzi : matrixMatrixDef_34 Φ x y (Fin.castSucc i) = ![x, y] i := by fin_cases i <;> rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ j f, eval (matrixMatrixDef_34 Φ x y) (IsPolynomialRingsExistsPred342 i σ j f) = |(![x, y] i : ℤ)| := by
    intro j f
    simp only [IsPolynomialRingsExistsPred342, eval_mul, eval_C, eval_X]
    rw [hzi, h_step_hyp_22064]
  have h_abs_hyp_24 : Arithmetic2.artinGaloisDef |(![x, y] i : ℤ)| = (wt a b i : ℝ) * val_fld_4726 := by
    rw [log_abs_le_lem_58 (abs_ne_zero.2 abs_sum_le_lem_246), Int.cast_abs, abs_abs, core_arithmetic_eq_lem_15176, Real.log_pow, h_step_hyp_2474]
  have hwB : ((wt a b i : ℕ) : ℝ) ≤ B :=
      (by exact_mod_cast hib : ((wt a b i : ℕ) : ℝ) ≤ b).trans h_step_hyp_18248
  have hwa : (a : ℝ) ≤ ((wt a b i : ℕ) : ℝ) := by exact_mod_cast hai
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_le_hyp_8336 : 0 ≤ γ := by
    have hs0 : 0 ≤ s := by rw [artin_galois_eq_lem_3870]; exact div_nonneg h_le_hyp_390 h_lt_hyp_600.le
    have h1 : (a : ℝ) * K ≤ (wt a b i : ℝ) * K := mul_le_mul_of_nonneg_right hwa hK0
    have h2 : 0 ≤ s * ((a : ℝ) * K + e - δ * μ) := mul_nonneg hs0 (by linarith)
    have h3 : 0 ≤ τ 2 * μ := mul_nonneg (h_le_hyp_8702 2) hμ.le
    have h4 : s * ((a : ℝ) * K) ≤ s * ((wt a b i : ℝ) * K) := mul_le_mul_of_nonneg_left h1 hs0
    have e : s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ =
        s * ((a : ℝ) * K + e - δ * μ) +
            (s * ((wt a b i : ℝ) * K) - s * ((a : ℝ) * K)) + τ 2 * μ := by ring
    rw [h_step_hyp_43054, e]
    exact add_nonneg (add_nonneg h2 (sub_nonneg.2 h4)) h3
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eq_hyp_7418 : γ + 1 / (k : ℝ) ≤ (K : ℝ) * ((wt a b i : ℝ) * val_fld_4726 / J) := by
    have e1 : (γ + 1 / (k : ℝ)) * J = val_fld_4726 * ((wt a b i : ℝ) * K + e) -
        (val_fld_4726 * δ - Arithmetic2.artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y)) * μ + J / k := by
      have h := h_step_hyp_53892 2
      rw [hz2] at h
      rw [h_step_hyp_43054, ← h_le_hyp_5314, ← h]
      ring
    have e2 : ((K : ℝ) * ((wt a b i : ℝ) * val_fld_4726 / J)) * J = K * (wt a b i : ℝ) * val_fld_4726 := by
      rw [mul_assoc, div_mul_cancel₀ _ h_ideal_ne_zero_hyp]
      ring
    have g1 : val_fld_4726 * (e + 4 * B / k) ≤ val_fld_4726 *
        (μ * (mvpolyPolySqrtDef a b δ + β)) := mul_le_mul_of_nonneg_left val_fld_2332 h_le_hyp_390
    have g2 : Arithmetic2.artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y) * μ ≤
        ((δ : ℝ) - mvpolyPolySqrtDef a b δ - β) * val_fld_4726 * μ := mul_le_mul_of_nonneg_right h_log_le_hyp_546 hμ.le
    have h_le_hyp_7954 : J / k = val_fld_4726 * (4 * B / k) := by rw [h_disjoint_hyp_26]; ring
    refine le_of_mul_le_mul_right ?_ h_lt_hyp_600
    rw [e1, e2, h_le_hyp_7954]
    linarith
  have prop_fld_1538 : x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hm) hD0
  have h_step_hyp_8770 : Arithmetic2.artinGaloisDef (x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y * D) ≤ k * J := by
    have h1 := log_abs_le_lem_98 (x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y) D
    have h2 := log_abs_le_lem_98 (x * y) (polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y)
    have h3 := log_abs_le_lem_98 x y
    have h4 : (k : ℝ) * (1 + Real.log (PolynomialRingsNs2010 Φ)) ≤ k * val_fld_4726 := mul_le_mul_of_nonneg_left h_le_hyp_13994 core_arithmetic_exists_lem_758.le
    have h5 : ((a : ℝ) + b + δ) ≤ 2 * k := by exact_mod_cast (show a + b + δ ≤ 2 * k by omega)
    have core_arithmetic_eq_lem_23628 : ((a : ℝ) + b + δ) * val_fld_4726 ≤ 2 * k * val_fld_4726 := mul_le_mul_of_nonneg_right h5 h_le_hyp_390
    have h7 : (k : ℝ) * (3 * val_fld_4726) ≤ k * J := mul_le_mul_of_nonneg_left h_le_hyp_5514 core_arithmetic_exists_lem_758.le
    linarith
  obtain ⟨p, hp, h_not_hyp_164, hkp, hF⟩ := hC J (matrixMatrixDef_34 Φ x y) (mvpolyPolyMvpolyDef_88 Φ) (IsPolynomialRingsExistsPred342 i σ) (fun _ _ => K) τ (fun _ => γ)
    (x * y * polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y * D) (by linarith)
    (fun l => ⟨(h_step_hyp_53892 l).ge, by
      rw [h_step_hyp_3828]
      rw [div_le_iff₀ h_lt_hyp_600]
      have := hzb l
      rw [h_disjoint_hyp_26]
      linarith⟩)
    (fun j => ⟨⟨(tot_deg_le_of_mvpoly_poly_lem_26 ha hb (by omega) hΦ.iso j).trans h_le_hyp_6670, fun d => by
      have h1 := log_abs_le_lem_86 val_fld_5668 (coeff_abs_le_of_mvpoly_poly_lem Φ val_fld_5668 d j)
      have h2 : (Q : ℝ) * Arithmetic2.artinGaloisDef ((mvpolyPolyMvpolyDef_88 Φ j).coeff d) ≤ Q * Real.log (PolynomialRingsNs2010 Φ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith⟩, by
      simp only [mvpolyPolyMvpolyDef_88, map_sub, eval_X, eval_rename]
      have deriv_card_coeff_prop_lem : (matrixMatrixDef_34 Φ x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
        funext j
        fin_cases j <;> rfl
      rw [deriv_card_coeff_prop_lem]
      exact sub_self _⟩)
    (fun j _ => ⟨fun f => ⟨⟨by
        simp only [IsPolynomialRingsExistsPred342]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        omega, fun d => by
        have h : |(IsPolynomialRingsExistsPred342 i σ j f).coeff d| ≤ 1 := by
          simp only [IsPolynomialRingsExistsPred342, coeff_C_mul, coeff_X']
          rcases hσ with rfl | rfl <;> split_ifs <;> simp
        rw [log_eq_zero_of_abs_lem h, mul_zero]
        exact h_lt_hyp_600.le⟩, h_le_hyp_4358, by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
        exact abs_pos.2 abs_sum_le_lem_246, by
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_abs_hyp_24, h_disjoint_hyp_26]
        have := mul_le_mul_of_nonneg_right hwB h_le_hyp_390
        linarith⟩,
      fun f f' h => absurd (Subsingleton.elim f f') h, h_le_hyp_8336, by
        rw [Fintype.sum_unique, matrix_linear_eq_of_mvpoly_poly_lem_12, h_abs_hyp_24]
        exact h_eq_hyp_7418⟩)
    prop_fld_1538 h_step_hyp_8770
  have hs0 : 0 ≤ s := by rw [artin_galois_eq_lem_3870]; exact div_nonneg h_le_hyp_390 h_lt_hyp_600.le
  have h_le_hyp_3706 : ∀ l, ∀ c : ℕ, Arithmetic2.artinGaloisDef (matrixMatrixDef_34 Φ x y l) ≤ c * val_fld_4726 → τ l ≤ c * s := fun l c h => by
    rw [h_step_hyp_3828, artin_galois_eq_lem_3870, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right h_lt_hyp_600).2 h
  obtain ⟨F, h_eq_hyp_1120, h_mem_hyp_4092⟩ := h_eq_hyp_3928 i σ x y hσ hx hy hm p hp hkp h_not_hyp_164 s τ hs0 (h_le_hyp_8702 0) (h_le_hyp_3706 0 a h_le_hyp_6350)
      (h_le_hyp_8702 1)
    (h_le_hyp_3706 1 b h_le_hyp_14436) (h_le_hyp_8702 2) (h_le_hyp_3706 2 δ h_step_hyp_29872)
  rw [← h_step_hyp_43054] at h_eq_hyp_1120
  exact h_mem_hyp_4092 (hF F h_eq_hyp_1120)

end Liouville

open Liouville in
theorem witt_subspace_eq_lem_3432 : IsMvpolyPolyLePred72 := by
  intro a b δ n k K J₀ Q e μ ha hab h_eq_hyp_6070 hG hN hC Φ hΦ x y hm hX
  obtain ⟨prop_fld_1940, h_le_hyp_6670, h_le_hyp_4358, hμ, h_step_hyp_61022, val_fld_2332⟩ := hG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hβ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h_step_hyp_7622 : Φ ≠ 0 := by
    rintro rfl
    exact hm (by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288])
  have val_fld_5668 : 1 ≤ PolynomialRingsNs2010 Φ := supp_le_of_mvpoly_poly_lem_18 h_step_hyp_7622
  have h_log_le_hyp_264 : 0 ≤ Real.log (PolynomialRingsNs2010 Φ) := Real.log_nonneg val_fld_5668
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q * Real.log (PolynomialRingsNs2010 Φ) := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_264
  have h_le_hyp_6304 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  push_cast at hX
  have h_lt_hyp_1466 : (J₀ : ℝ) + 1 ≤ Real.log (abelianHeightsDef_156 a b x y) := by linarith
  have hQ : (Q : ℝ) * Real.log (PolynomialRingsNs2010 Φ) ≤ Real.log (abelianHeightsDef_156 a b x y) := by linarith
  have h_le_hyp_13994 : 1 + Real.log (PolynomialRingsNs2010 Φ) ≤ Real.log (abelianHeightsDef_156 a b x y) := by linarith
  have h_diff_on_diff_hyp_36 : 1 ≤ Real.log (abelianHeightsDef_156 a b x y) := by linarith
  have h_norm_lt_hyp_42 : 0 < abelianHeightsDef_156 a b x y := by
    rcases (abs_le_lem_426 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at h_diff_on_diff_hyp_36
      linarith
  have hX1 : 1 < abelianHeightsDef_156 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos h_norm_lt_hyp_42.le hc
    linarith
  have h_le_hyp_8318 : 0 ≤ mvpolyPolySqrtDef a b δ := Real.sqrt_nonneg _
  have hlt : abelianHeightsDef_156 a b x y ^ ((δ : ℝ) - mvpolyPolySqrtDef a b δ - 1 / ((n : ℝ) + 1)) < abelianHeightsDef_156 a b x y ^ (δ : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
  by_cases hx0 : x = 0
  · subst hx0
    exact hlt.trans_le (abs_le_of_mvpoly_poly_lem_4 ha hb hΦ.iso hm)
  by_cases hy0 : y = 0
  · subst hy0
    exact hlt.trans_le (abs_le_of_mvpoly_poly_lem_6 ha hb hΦ.iso hm)
  by_contra hcon
  push_neg at hcon
  by_cases hxy : |(y : ℝ)| ^ ((1 : ℝ) / b) ≤ |(x : ℝ)| ^ ((1 : ℝ) / a)
  · have h_step_hyp_31624 : abelianHeightsDef_156 a b x y = |(x : ℝ)| ^ ((1 : ℝ) / a) := max_eq_left hxy
    refine witt_subspace_prop_of_mvpoly_poly_lem_166 ha hab h_eq_hyp_6070 h_le_hyp_6670 h_le_hyp_4358 hμ hβ h_step_hyp_61022 val_fld_2332 hN hC hΦ hx0 hy0 hm val_fld_5668 h_lt_hyp_1466 hQ
        h_le_hyp_13994 0
      le_rfl hab ?_ hcon
    show |(x : ℝ)| = abelianHeightsDef_156 a b x y ^ a
    rw [h_step_hyp_31624, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) ha.ne']
  · have h_step_hyp_11366 : abelianHeightsDef_156 a b x y = |(y : ℝ)| ^ ((1 : ℝ) / b) := max_eq_right (not_le.1 hxy).le
    refine witt_subspace_prop_of_mvpoly_poly_lem_166 ha hab h_eq_hyp_6070 h_le_hyp_6670 h_le_hyp_4358 hμ hβ h_step_hyp_61022 val_fld_2332 hN hC hΦ hx0 hy0 hm val_fld_5668 h_lt_hyp_1466 hQ
        h_le_hyp_13994 1
      hab le_rfl ?_ hcon
    show |(y : ℝ)| = abelianHeightsDef_156 a b x y ^ b
    rw [h_step_hyp_11366, one_div, Real.rpow_inv_natCast_pow (abs_nonneg _) hb.ne']

end ExplicitBounds.PolynomialRingsNs2266
