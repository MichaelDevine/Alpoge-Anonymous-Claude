import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.General.ExpLogEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace aux_sym_8266.aux_sym_6392.AuxNs1058

open aux_sym_8266.aux_sym_6392

def aux_decl_794 {D : ℕ} (e : Fin 4 → Fin D) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

theorem aux_eq_lem_2430 {D : ℕ} (e : Fin 4 → Fin D) (i : Fin 4) : aux_decl_794 e i = e i := by
  simp [aux_decl_794]

theorem aux_eq_lem_14357 {D : ℕ} {e e' : Fin 4 → Fin D} (h : aux_decl_794 e = aux_decl_794 e') : e = e' := by
  funext i
  apply Fin.ext
  rw [← aux_eq_lem_2430 e i, ← aux_eq_lem_2430 e' i, h]

def sumDef_170 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) : MvPolynomial (Fin 4) ℤ :=
  ∑ e : Fin 4 → Fin D, MvPolynomial.monomial (aux_decl_794 e) (((c e : ℕ) : ℤ))

theorem coeff_eq_lem_154 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (e : Fin 4 → Fin D) :
    (sumDef_170 c).coeff (aux_decl_794 e) = ((c e : ℕ) : ℤ) := by
  rw [sumDef_170, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [MvPolynomial.coeff_monomial, if_neg (fun h => hb (aux_eq_lem_14357 h))]
  · intro h
    exact absurd (Finset.mem_univ e) h

theorem coeff_eq_zero_lem_6 {D B : ℕ} (c : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (hm : ∀ e : Fin 4 → Fin D, aux_decl_794 e ≠ m) : (sumDef_170 c).coeff m = 0 := by
  rw [sumDef_170, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [MvPolynomial.coeff_monomial, if_neg (hm e)]

theorem eq_of_coeff_lem_13 {D B : ℕ} (c c' : (Fin 4 → Fin D) → Fin B) (m : Fin 4 →₀ ℕ)
    (h : (sumDef_170 c - sumDef_170 c').coeff m ≠ 0) : ∃ e : Fin 4 → Fin D, aux_decl_794 e = m := by
  by_contra hn
  push_neg at hn
  apply h
  rw [MvPolynomial.coeff_sub, coeff_eq_zero_lem_6 c m hn, coeff_eq_zero_lem_6 c' m hn, sub_zero]

theorem aux_lt_lem_342 {D B : ℕ} (hD : 0 < D) (c c' : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (sumDef_170 c - sumDef_170 c').degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  obtain ⟨e, rfl⟩ := eq_of_coeff_lem_13 c c' m (MvPolynomial.mem_support_iff.mp hm)
  rw [aux_eq_lem_2430]
  exact (e i).isLt

theorem aux_lt_lem_201 {D B : ℕ} (hD : 0 < D) (c : (Fin 4 → Fin D) → Fin B) (i : Fin 4) :
    (sumDef_170 c).degreeOf i < D := by
  rw [MvPolynomial.degreeOf_lt_iff hD]
  intro m hm
  by_cases hx : ∃ e : Fin 4 → Fin D, aux_decl_794 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [aux_eq_lem_2430]
    exact (e i).isLt
  · push_neg at hx
    exact absurd (coeff_eq_zero_lem_6 c m hx) (MvPolynomial.mem_support_iff.mp hm)

theorem coeff_le_lem_27 {D T : ℕ} (c : (Fin 4 → Fin D) → Fin (2 ^ T + 1)) (m : Fin 4 →₀ ℕ) :
    |(sumDef_170 c).coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, aux_decl_794 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [coeff_eq_lem_154]
    have h1 : ((c e : ℕ) : ℤ) ≤ 2 ^ T := by
      have := (c e).isLt
      exact_mod_cast (by omega : (c e : ℕ) ≤ 2 ^ T)
    rw [abs_of_nonneg (by positivity)]
    exact h1
  · push_neg at hx
    rw [coeff_eq_zero_lem_6 c m hx]
    simp

theorem coeff_le_lem_5 {D T : ℕ} (c c' : (Fin 4 → Fin D) → Fin (2 ^ T + 1))
    (m : Fin 4 →₀ ℕ) : |(sumDef_170 c - sumDef_170 c').coeff m| ≤ 2 ^ T := by
  by_cases hx : ∃ e : Fin 4 → Fin D, aux_decl_794 e = m
  · obtain ⟨e, rfl⟩ := hx
    rw [MvPolynomial.coeff_sub, coeff_eq_lem_154, coeff_eq_lem_154]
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
    rw [MvPolynomial.coeff_sub, coeff_eq_zero_lem_6 c m hx, coeff_eq_zero_lem_6 c' m hx]
    simp

theorem complex_coeff_eq_of_mvpoly_lem {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ)
    (S : Finset (Fin 4 →₀ ℕ)) (hS : F.support ⊆ S) :
    A.mvpolyComplexCoeffDef_17 Λ ℓ F t s = ∑ m ∈ S, ((F.coeff m : ℤ) : ℂ) *
      ∏ i, A.complexFinsetProdDef_2 Λ ℓ i (A.aux_sym_9820 Λ ℓ i t s) ^ (2 * (aux_sym_4818 ℓ - m i)) *
        A.aux_sym_8053 Λ ℓ i (A.aux_sym_9820 Λ ℓ i t s) ^ (m i) := by
  rw [A.mvpolyComplexCoeffDef_17]
  apply Finset.sum_subset hS
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

theorem eq_of_mvpoly_complex_lem_43 {l : ℂ} (Λ : AuxNs420 l) (ℓ : ℕ) (F G : MvPolynomial (Fin 4) ℤ) (t s : ℂ) :
    A.mvpolyComplexCoeffDef_17 Λ ℓ (F - G) t s = A.mvpolyComplexCoeffDef_17 Λ ℓ F t s - A.mvpolyComplexCoeffDef_17 Λ ℓ G t s := by
  classical
  have h1 : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have h2 : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h3 : (F - G).support ⊆ F.support ∪ G.support := MvPolynomial.support_sub _ F G
  rw [complex_coeff_eq_of_mvpoly_lem Λ ℓ F t s _ h1, complex_coeff_eq_of_mvpoly_lem Λ ℓ G t s _ h2, complex_coeff_eq_of_mvpoly_lem Λ ℓ (F - G) t s _ h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_sub]
  push_cast
  ring

theorem aux_lt_lem_1089 (M δ x y : ℝ) (hδ : 0 < δ) (hx : |x| ≤ M) (hy : |y| ≤ M)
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
  have aux_sym_8407 := Nat.floor_le hy0
  have aux_sym_6691 := Nat.lt_floor_add_one ((y + M) / δ)
  rw [h] at a1 a2
  have e : x - y = ((x + M) / δ - (y + M) / δ) * δ := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hδ]
  have : |(x + M) / δ - (y + M) / δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  nlinarith

theorem complex_norm_le_lem_117 (ℓ T k : ℕ) :
    ‖(A.aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ))‖ ≤ 1 := by
  have e : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((T : ℕ) : ℂ) =
      ((2 * Real.pi * k / T : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    A.aux_sym_74, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, A.aux_sym_7793]
  have := sq_nonneg (ℓ : ℝ)
  linarith

theorem complex_eq_zero_lem_45 (j n : ℕ) : ((j : ℂ) / (n : ℂ)).im = 0 := by
  rw [show (j : ℂ) / (n : ℂ) = ((j / n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]

theorem aux_lem_11406 (h3f : A.numberFieldMvpolyRingHomDef_7) : A.aux_sym_705 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi
  have hℓ := H.aux_sym_464
  have h_step_47870 : 1 ≤ ℓ := by omega
  have hD : 0 < aux_sym_4818 ℓ := by unfold aux_sym_4818; positivity
  set M := A.aux_sym_1090 ℓ with hM
  set ε := A.aux_decl_401 ℓ with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have h_step_17569 : 0 ≤ A.aux_sym_7793 ℓ * (aux_sym_5232 ℓ : ℝ) := by unfold A.aux_sym_7793; positivity
  have hM1 : 1 ≤ M := by rw [hM, A.aux_sym_1090]; exact Real.one_le_exp (by linarith)
  have aux_sym_3785 : ε ≤ 1 := by rw [hε, A.aux_decl_401, Real.exp_le_one_iff]; linarith
  set δ := 2 * ε / 3 with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  set K := ⌊2 * M / δ⌋₊ with hK
  let aux_sym_5862 : Fin n1 → ℂ := fun j => ((j : ℕ) : ℂ) / (n1 : ℂ)
  let sp : Fin (2 * aux_sym_5232 ℓ) → ℂ := fun k => (A.aux_sym_74 ℓ : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / ((2 * aux_sym_5232 ℓ : ℕ) : ℂ))
  let cell : ℝ → Fin (K + 1) := fun x => ⟨min ⌊(x + M) / δ⌋₊ K, by omega⟩
  let val : ((Fin 4 → Fin (aux_sym_4818 ℓ)) → Fin (2 ^ aux_sym_5232 ℓ + 1)) → (Fin n1 × Fin (2 * aux_sym_5232 ℓ) × Fin 2 → Fin (K + 1)) :=
    fun c p => cell (if p.2.2 = 0 then (A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c) (aux_sym_5862 p.1) (sp p.2.1)).re
      else (A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c) (aux_sym_5862 p.1) (sp p.2.1)).im)
  have h_step_40890 := aux_lem_28809 ℓ n1 hℓ hhi
  have hcard : Fintype.card (Fin n1 × Fin (2 * aux_sym_5232 ℓ) × Fin 2 → Fin (K + 1)) <
      Fintype.card ((Fin 4 → Fin (aux_sym_4818 ℓ)) → Fin (2 ^ aux_sym_5232 ℓ + 1)) := by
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
    have hlt : (((K + 1) ^ (n1 * (2 * aux_sym_5232 ℓ * 2)) : ℕ) : ℝ) <
        (((2 ^ aux_sym_5232 ℓ + 1) ^ (aux_sym_4818 ℓ ^ 4) : ℕ) : ℝ) := by
      push_cast
      calc ((K : ℝ) + 1) ^ (n1 * (2 * aux_sym_5232 ℓ * 2)) ≤ (4 * M / ε) ^ (n1 * (2 * aux_sym_5232 ℓ * 2)) := by
            apply pow_le_pow_left₀ (by positivity)
            exact_mod_cast hK1
        _ = (4 * M / ε) ^ (4 * aux_sym_5232 ℓ * n1) := by ring_nf
        _ < (2 : ℝ) ^ (aux_sym_5232 ℓ * aux_sym_4818 ℓ ^ 4) := h_step_40890
        _ = ((2 : ℝ) ^ aux_sym_5232 ℓ) ^ (aux_sym_4818 ℓ ^ 4) := pow_mul _ _ _
        _ ≤ ((2 : ℝ) ^ aux_sym_5232 ℓ + 1) ^ (aux_sym_4818 ℓ ^ 4) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
    exact_mod_cast hlt
  obtain ⟨c, c', aux_sym_8036, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hcard
  have aux_sym_7917 : ∀ (c0 : (Fin 4 → Fin (aux_sym_4818 ℓ)) → Fin (2 ^ aux_sym_5232 ℓ + 1)) (j : Fin n1) (k : Fin (2 * aux_sym_5232 ℓ)),
      ‖A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c0) (aux_sym_5862 j) (sp k)‖ ≤ M := by
    intro c0 j k
    refine (h3f l Λ ℓ K1 ι l1 r H (sumDef_170 c0) (aux_lt_lem_201 hD c0) (coeff_le_lem_27 c0)).2.2.2
      (aux_sym_5862 j) (sp k) ?_ (complex_norm_le_lem_117 ℓ (2 * aux_sym_5232 ℓ) k)
    rw [complex_eq_zero_lem_45, abs_zero, A.aux_sym_6285]
    positivity
  refine ⟨sumDef_170 c - sumDef_170 c', ?_, aux_lt_lem_342 hD c c', coeff_le_lem_5 c c', ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp aux_sym_8036
    intro h0
    have := congrArg (fun F : MvPolynomial (Fin 4) ℤ => F.coeff (aux_decl_794 e)) h0
    simp only [MvPolynomial.coeff_sub, coeff_eq_lem_154, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at this
    exact he (Fin.ext (by exact_mod_cast this))
  · intro j hj k hk
    have aux_sym_8919 := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 0)
    have aux_sym_6739 := congrFun heq (⟨j, hj⟩, ⟨k, hk⟩, 1)
    simp only [val, cell, if_pos rfl, Fin.mk.injEq] at aux_sym_8919
    simp only [val, cell, show (1 : Fin 2) ≠ 0 by decide, if_false, Fin.mk.injEq] at aux_sym_6739
    set z := A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c) (aux_sym_5862 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    set w := A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c') (aux_sym_5862 ⟨j, hj⟩) (sp ⟨k, hk⟩)
    have hz := aux_sym_7917 c ⟨j, hj⟩ ⟨k, hk⟩
    have hw := aux_sym_7917 c' ⟨j, hj⟩ ⟨k, hk⟩
    have h1 := aux_lt_lem_1089 M δ z.re w.re aux_sym_6035 ((Complex.abs_re_le_norm z).trans hz)
      ((Complex.abs_re_le_norm w).trans hw) aux_sym_8919
    have h2 := aux_lt_lem_1089 M δ z.im w.im aux_sym_6035 ((Complex.abs_im_le_norm z).trans hz)
      ((Complex.abs_im_le_norm w).trans hw) aux_sym_6739
    have e : A.mvpolyComplexCoeffDef_17 Λ ℓ (sumDef_170 c - sumDef_170 c') ((j : ℂ) / (n1 : ℂ))
        ((A.aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
          ((2 * aux_sym_5232 ℓ : ℕ) : ℂ))) = z - w := eq_of_mvpoly_complex_lem_43 Λ ℓ _ _ _ _
    rw [e]
    have hsq : ‖z - w‖ ^ 2 < ε ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      have u1 : (z.re - w.re) * (z.re - w.re) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
        nlinarith
      have aux_sym_8753 : (z.im - w.im) * (z.im - w.im) < δ ^ 2 := by
        have := sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
        nlinarith
      have : 2 * δ ^ 2 ≤ ε ^ 2 := by rw [hδ]; nlinarith
      linarith
    exact (lt_of_pow_lt_pow_left₀ 2 hε0.le hsq).le

end aux_sym_8266.aux_sym_6392.AuxNs1058
