import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.CoreArithmetic.CoreArithmeticNs554CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

open AbelianHeightsNs446.MatrixLinearNs1640

def norm_exists_lem_136 {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem polynomial_rings_eq_lem_956 {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : norm_exists_lem_136 e i = e i := by
  simp [norm_exists_lem_136]

theorem mvpoly_poly_eq_lem_2292 {D : ℕ} {e e' : Fin 4 → Fin D} (h : norm_exists_lem_136 e = norm_exists_lem_136 e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← polynomial_rings_eq_lem_956 e i, ← polynomial_rings_eq_lem_956 e' i, h]

def mvpolyPolyCoeffDef_48 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (norm_exists_lem_136 e) (((c e : ℕ) : ℤ))

theorem coeff_eq_lem_806 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (mvpolyPolyCoeffDef_48 c).coeff (norm_exists_lem_136 e) = ((c e : ℕ) : ℤ) := by
  rw [mvpolyPolyCoeffDef_48, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (mvpoly_poly_eq_lem_2292 h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem coeff_eq_zero_lem_32 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, norm_exists_lem_136 e ≠ m) : (mvpolyPolyCoeffDef_48 c).coeff m = 0 := by
  rw [mvpolyPolyCoeffDef_48, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem polynomial_rings_eq_of_coeff_lem_16 {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (mvpolyPolyCoeffDef_48 c - mvpolyPolyCoeffDef_48 c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, norm_exists_lem_136 e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, coeff_eq_zero_lem_32 c m hn, coeff_eq_zero_lem_32 c' m hn, sub_zero]

theorem deg_lt_lem_12 {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (mvpolyPolyCoeffDef_48 c - mvpolyPolyCoeffDef_48 c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := polynomial_rings_eq_of_coeff_lem_16 c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [polynomial_rings_eq_lem_956]
  exact (e i).isLt

theorem deg_lt_lem_2 {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (mvpolyPolyCoeffDef_48 c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, norm_exists_lem_136 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [polynomial_rings_eq_lem_956]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (coeff_eq_zero_lem_32 c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem coeff_abs_le_lem_32 {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(mvpolyPolyCoeffDef_48 c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, norm_exists_lem_136 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [coeff_eq_lem_806]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [coeff_eq_zero_lem_32 c m hx]
    simp

theorem coeff_abs_le_lem_4 {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(mvpolyPolyCoeffDef_48 c - mvpolyPolyCoeffDef_48 c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, norm_exists_lem_136 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, coeff_eq_lem_806, coeff_eq_lem_806]
    have h1 : (c e : ℕ) ≤ 2 ^ T := by have := (c e).isLt; omega
    have h2 : (c' e : ℕ) ≤ 2 ^ T := by have := (c' e).isLt; omega
    rw [abs_le]
    constructor
    · have : ((c' e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h2
      have : (0 : ℤ) ≤ ((c e : ℕ) : ℤ) := by positivity
      linarith
    · have : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by exact_mod_cast h1
      have : (0 : ℤ) ≤ ((c' e : ℕ) : ℤ) := by positivity
      linarith
  · push_neg at hx
    rw [MvPolynomial.coeff_sub, coeff_eq_zero_lem_32 c m hx, coeff_eq_zero_lem_32 c' m hx]
    simp

theorem coeff_sum_mem_of_mvpoly_poly_lem_10 {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.mvpolyPolySuppDef_78 Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.prodDef_48 Λ ℓ i (A.hasDerivDef_8 Λ ℓ i t s) ^ (2 * (abelianHeightsDef_396 ℓ - m i)) *
        A.CombinatoricsGraphNs800 Λ ℓ i (A.hasDerivDef_8 Λ ℓ i t s) ^ (m i) := by
  rw [A.mvpolyPolySuppDef_78]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1172 {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.mvpolyPolySuppDef_78 Λ ℓ (F - G) t s = A.mvpolyPolySuppDef_78 Λ ℓ F t s - A.mvpolyPolySuppDef_78 Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [coeff_sum_mem_of_mvpoly_poly_lem_10 Λ ℓ F t s _ h1, coeff_sum_mem_of_mvpoly_poly_lem_10 Λ ℓ G t s _ h2, coeff_sum_mem_of_mvpoly_poly_lem_10 Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem abs_lt_lem_444 (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (h : min ⌊(x + M) / δ⌋₊ ⌊2 * M / δ⌋₊ = min ⌊(y + M) / δ⌋₊ ⌊2 * M / δ⌋₊) : |x - y| < δ := by
  have hx0 : 0 ≤ (x + M) / δ := div_nonneg (by linarith [neg_abs_le x]) hδ.le
  have hy0 : 0 ≤ (y + M) / δ := div_nonneg (by linarith [neg_abs_le y]) hδ.le
  have hx1 : ⌊(x + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self x]) hδ.le)
  have hy1 : ⌊(y + M) / δ⌋₊ ≤ ⌊2 * M / δ⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith [le_abs_self y]) hδ.le)
  rw [min_eq_left hx1, min_eq_left hy1] at h
  have a1 := Nat.floor_le hx0
  have a2 := Nat.lt_floor_add_one ((x + M) / δ)
  have mvpoly_poly_eq_lem_1986 := Nat.floor_le hy0
  have polynomial_rings_eq_lem_4406 := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem norm_le_lem_892 (ℓ T k : ℕ) :
    ‖(A.core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.core_arithmetic_le_lem_14, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.rho]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem polynomial_rings_eq_zero_lem_358 (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem polynomial_rings_eq_lem_2492 (h3f : A.IsMvpolyPolyDiffOnLePred) : A.MatrixLinearNs224 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.prop_fld_20
  have h_le_hyp_13276 : 1 ≤ ℓ := by omega
  have hD : 0 < abelianHeightsDef_396 ℓ := by unfold abelianHeightsDef_396; positivity
  set M := A.MatrixLinearNs328 ℓ with hM
  set ε := A.expDef_4 ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h_le_hyp_4874 : 0 ≤ A.rho ℓ * (CoreArithmeticNs1994 ℓ : ℝ) := by unfold A.rho; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.MatrixLinearNs328]; exact Real.one_le_exp (by linarith)
  have prop_fld_734 : ε ≤ 1 := by rw [hε, A.expDef_4, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have prop_fld_1244 : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let submoduleDef_184 : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * CoreArithmeticNs1994 ℓ) → ℂ := fun k => (A.core_arithmetic_le_lem_14 ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (abelianHeightsDef_396 ℓ)) → Fin (2 ^ CoreArithmeticNs1994 ℓ + 1)) → (Fin n1 × Fin (2 * CoreArithmeticNs1994 ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c) (submoduleDef_184 p.1) (sp p.2.1)).re
      else (A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c) (submoduleDef_184 p.1) (sp p.2.1)).im)
  have h_card_hyp_132 := core_arithmetic_le_lem_5894 ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * CoreArithmeticNs1994 ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (abelianHeightsDef_396 ℓ)) → Fin (2 ^ CoreArithmeticNs1994 ℓ + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 4 * M / ε := by
      push_cast
      have := Nat.floor_le (show 0 ≤ 2 * M / δ by positivity)
      have e : 2 * M / δ = 3 * M / ε := by rw [hδ]; field_simp
      rw [← hK, e] at this
      have h3 : 3 * M / ε + 1 ≤ 4 * M / ε := by
        rw [div_add_one hε0.ne', div_le_div_iff_of_pos_right hε0]
        linarith
      linarith
    have hlt : (((K + 1) ^ (n1 * (2 * CoreArithmeticNs1994 ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ CoreArithmeticNs1994 ℓ + 1) ^ (abelianHeightsDef_396 ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * CoreArithmeticNs1994 ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * CoreArithmeticNs1994 ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * CoreArithmeticNs1994 ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (CoreArithmeticNs1994 ℓ * abelianHeightsDef_396 ℓ ^ 4) := h_card_hyp_132
        _ = ((2 : ℝ) ^ CoreArithmeticNs1994 ℓ) ^ (abelianHeightsDef_396 ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ CoreArithmeticNs1994 ℓ + 1) ^ (abelianHeightsDef_396 ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', coeff_ne_zero_of_val_lem, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ (c0 : (Fin 4 → Fin (abelianHeightsDef_396 ℓ)) → Fin (2 ^ CoreArithmeticNs1994 ℓ + 1)) (j : Fin n1) (k : Fin (2 * CoreArithmeticNs1994 ℓ)),
      ‖A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c0) (submoduleDef_184 j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (mvpolyPolyCoeffDef_48 c0) (deg_lt_lem_2 hD c0) (coeff_abs_le_lem_32 c0)).2.2.2
      (submoduleDef_184 j) (sp k) ?_ (norm_le_lem_892 ℓ (2 * CoreArithmeticNs1994 ℓ) k)
    rw [polynomial_rings_eq_zero_lem_358, abs_zero, A.abelianHeightsDef_498]
    positivity
  refine ⟨mvpolyPolyCoeffDef_48 c - mvpolyPolyCoeffDef_48 c', ?_, deg_lt_lem_12 hD c c', coeff_abs_le_lem_4 c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (norm_exists_lem_136 e)) h0
    simp only [MvPolynomial.coeff_sub, coeff_eq_lem_806, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have core_arithmetic_eq_of_has_deriv_lem := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at core_arithmetic_eq_of_has_deriv_lem_2
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at core_arithmetic_eq_of_has_deriv_lem
    set z := A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c) (submoduleDef_184 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c') (submoduleDef_184 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := supp_coeff_le_of_mvpoly_poly_lem_80 c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := supp_coeff_le_of_mvpoly_poly_lem_80 c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := abs_lt_lem_444 M δ z.re w.re prop_fld_1244 ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) core_arithmetic_eq_of_has_deriv_lem_2
    have h2 := abs_lt_lem_444 M δ z.im w.im prop_fld_1244 ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) core_arithmetic_eq_of_has_deriv_lem
    have e : A.mvpolyPolySuppDef_78 Λ ℓ (mvpolyPolyCoeffDef_48 c - mvpolyPolyCoeffDef_48 c') ((j : ℂ) / (n1 : ℂ))
        ((A.core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ))) = z - w := polynomial_rings_eq_of_mvpoly_poly_lem_1172 Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have core_arithmetic_eq_lem_20322 : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554
