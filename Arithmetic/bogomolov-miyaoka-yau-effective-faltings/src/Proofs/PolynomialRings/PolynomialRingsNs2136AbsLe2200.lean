import Proofs.CoreArithmetic.CoreArithmeticNs1710CoreArithmeticLe

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs2136
open CoreArithmeticNs1710

variable {R : Type} [CommRing R] {g : ℕ}

private theorem abs_le_lem_2200 (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (k : ℕ) : ν (k : R) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    calc ν ((k : R) + 1) ≤ ν (k : R) + ν 1 := map_add_le_add ν _ _
      _ ≤ k + 1 := by linarith

private theorem abs_le_lem_304 (s : ℕ) : s ≤ 2 ^ s := Nat.lt_two_pow_self.le

private theorem polynomial_rings_le_lem_410 {c x : ℕ} (hc : c ≤ x + 2) : c * x ≤ ex x := by
  unfold ex
  calc c * x ≤ (x + 2) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hc (by omega)
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem polynomial_rings_eq_lem_12 (k m s : ℕ) : ex^[k] (ex^[m] s) = ex^[m + k] s := by
  rw [← Function.iterate_add_apply, Nat.add_comm]

private theorem mvpoly_poly_tot_deg_le_lem_34 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem mvpoly_poly_tot_deg_le_lem_110 (i : Fin 2) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 2) R).totalDegree ≤ k := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

private theorem tot_deg_le_of_mvpoly_poly_lem_30 {a b : ℕ} (hab : a ≤ b) {F : MvPolynomial (Fin 2) R}
    (hF : IsMvpolyPolySuppLtPred4 a b F) : F.totalDegree ≤ b := by
  have hG : (F - X 1 ^ a + X 0 ^ b).totalDegree ≤ b := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    have hw := hF m hm
    rw [mvpoly_poly_tot_deg_le_lem_34]
    by_contra hc
    have h1 : b * a ≤ (m 0 + m 1) * a := Nat.mul_le_mul_right a (not_le.mp hc).le
    have h2 : m 1 * a ≤ m 1 * b := Nat.mul_le_mul_left (m 1) hab
    nlinarith
  have hF' : F = (F - X 1 ^ a + X 0 ^ b) + X 1 ^ a - X 0 ^ b := by ring
  rw [hF']
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le hG ((mvpoly_poly_tot_deg_le_lem_110 1 a).trans hab))) (mvpoly_poly_tot_deg_le_lem_110 0 b))

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (F : MvPolynomial (Fin 2) R) : (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  conv_lhs => unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m + Finsupp.single 1 1 ∈ F.support := by
    rw [mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    intro h
    rw [h, zero_mul] at hm
    exact hm rfl
  have := le_totalDegree hm'
  rw [mvpoly_poly_tot_deg_le_lem_34] at this ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply] at this
  simp at this
  omega

private theorem deriv_coeff_le_of_mvpoly_poly_lem (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {F : MvPolynomial (Fin 2) R} {E : ℕ}
    (IsPolyCoeffNatDegLePred6 : F.totalDegree ≤ 2 ^ E) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ E) (m : Fin 2 →₀ ℕ) :
    ν ((pderiv 1 F).coeff m) ≤ 2 ^ (2 * E) := by
  rw [coeff_pderiv]
  by_cases h0 : F.coeff (m + Finsupp.single 1 1) = 0
  · rw [h0, zero_mul, map_zero]
    positivity
  · have hm' : m + Finsupp.single 1 1 ∈ F.support := mem_support_iff.2 h0
    have hdm := le_totalDegree hm'
    rw [mvpoly_poly_tot_deg_le_lem_34] at hdm
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hdm
    simp at hdm
    have hk : m 1 + 1 ≤ 2 ^ E := by omega
    have hn : ν ((m 1 : R) + 1) ≤ 2 ^ E := by
      have := abs_le_lem_2200 ν hν (m 1 + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hk)
    calc ν (F.coeff (m + Finsupp.single 1 1) * ((m 1 : R) + 1))
        ≤ ν (F.coeff (m + Finsupp.single 1 1)) * ν ((m 1 : R) + 1) := map_mul_le_mul ν _ _
      _ ≤ 2 ^ E * 2 ^ E := mul_le_mul (hc _) hn (by positivity) (by positivity)
      _ = 2 ^ (2 * E) := by rw [← pow_add, two_mul]

private theorem artin_galois_le_lem_50 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogExpLePred10) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s s' : ℕ} {y : R⸨X⸩} (h : AbelianHeightsNs314 ν s y)
    (hs : s ≤ s') : AbelianHeightsNs314 ν s' y :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 R ν hν).2.1 s y h).1 s' hs

private theorem artin_galois_le_lem_500 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogExpLePred10) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} (hs : 1 ≤ s) {y z : R⸨X⸩}
    (hy : AbelianHeightsNs314 ν s y) (hz : AbelianHeightsNs314 ν s z) : AbelianHeightsNs314 ν (2 * s) (y + z) := by
  have h := (witt_subspace_eq_of_mvpoly_poly_lem_350 R ν hν).2.2.1 (Fin 2) Finset.univ ![y, z] s
    (by simpa using (Nat.pow_le_pow_right (by norm_num) hs : 2 ^ 1 ≤ 2 ^ s))
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using h

private theorem polynomial_rings_eq_lem_5486 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogExpLePred10) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {C : CoreArithmeticNs2430 R g} {a s : ℕ} (hs : 1 ≤ s)
    (convex_measure_prop_lem_1812 : a ≤ s) (b : Fin a → ℕ) (hb : ∀ h, b h ≤ s) (hf : ∀ j ≤ a, AbelianHeightsNs314 ν s (C.f j)) :
    AbelianHeightsNs314 ν (8 * s) (C.polynomial_rings_eq_lem_74 fun h => (b h : R)) := by
  have h_abs_hyp_36 : ∀ h ∈ (Finset.univ : Finset (Fin a)), AbelianHeightsNs314 ν (2 * s) ((b h : R) • C.f h) := by
    intro h _
    refine ((witt_subspace_eq_of_mvpoly_poly_lem_350 R ν hν).2.1 s _ (hf h h.2.le)).2.2.2.1 _ ?_
    exact (abs_le_lem_2200 ν hν _).trans (by exact_mod_cast (hb h).trans (abs_le_lem_304 s))
  have hsum := (witt_subspace_eq_of_mvpoly_poly_lem_350 R ν hν).2.2.1 (Fin a) Finset.univ (fun h => (b h : R) • C.f h) (2 * s)
    (by simp; exact convex_measure_prop_lem_1812.trans ((abs_le_lem_304 s).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))) h_abs_hyp_36
  have h := artin_galois_le_lem_500 witt_subspace_eq_of_mvpoly_poly_lem_350 hν (by omega) (artin_galois_le_lem_50 witt_subspace_eq_of_mvpoly_poly_lem_350 hν (hf a le_rfl) (by omega : s ≤ 2 * (2 * s))) hsum
  exact artin_galois_le_lem_50 witt_subspace_eq_of_mvpoly_poly_lem_350 hν h (by omega)

private theorem deriv_prop_of_mvpoly_poly_lem_14 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsLogExpLePred10) {ν : RingSeminorm R} (hν : ν 1 ≤ 1) {s : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (IsPolyCoeffNatDegLePred6 : F.totalDegree ≤ s) (hc : ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s)
    (hy : AbelianHeightsNs314 ν s y) (hz : AbelianHeightsNs314 ν s z) : AbelianHeightsNs314 ν (ex^[6] s) (aeval ![y, z] (pderiv 1 F)) := by
  have h3 : s ≤ ex^[3] s := combinatorics_graph_le_lem_1586 (Nat.zero_le 3) s
  have h4 : 2 * ex^[3] s ≤ ex^[4] s := by
    rw [show ex^[4] s = ex (ex^[3] s) from Function.iterate_succ_apply' ex 3 s]
    exact polynomial_rings_le_lem_410 (by omega)
  have hd : (pderiv 1 F).totalDegree ≤ ex^[4] s :=
    (deriv_tot_deg_le_of_mvpoly_poly_lem_30 F).trans (IsPolyCoeffNatDegLePred6.trans (h3.trans (combinatorics_graph_le_lem_1586 (by norm_num) s)))
  have hcd : ∀ m, ν ((pderiv 1 F).coeff m) ≤ 2 ^ ex^[4] s := fun m =>
    (deriv_coeff_le_of_mvpoly_poly_lem ν hν (IsPolyCoeffNatDegLePred6.trans (h3.trans (abs_le_lem_304 _))) hc m).trans
      (pow_le_pow_right₀ (by norm_num) h4)
  have h_le_hyp_1842 : s ≤ ex^[4] s := combinatorics_graph_le_lem_1586 (Nat.zero_le 4) s
  have := (witt_subspace_eq_of_mvpoly_poly_lem_350 R ν hν).2.2.2.1 (ex^[4] s) y z (pderiv 1 F) (artin_galois_le_lem_50 witt_subspace_eq_of_mvpoly_poly_lem_350 hν hy h_le_hyp_1842) (artin_galois_le_lem_50 witt_subspace_eq_of_mvpoly_poly_lem_350 hν hz h_le_hyp_1842) hd hcd
  have e : ex (ex (ex^[4] s)) = ex^[6] s := by rw [← polynomial_rings_eq_lem_12 2 4 s]; rfl
  rwa [e] at this

theorem polynomial_rings_prop_lem_1524 (val_fld_3016 : WittMvpolyPolyStruct18) (val_fld_5762 : IsLogExpLePred10) {C : CoreArithmeticNs2430 R g} (hg : 0 < g) {t : R}
    {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R} (hd : C.IsMvpolyPolyDerivExistsPred28 t b b' d)
    (h₁ : CoreArithmeticEchelonNs2 (2 * g) (C.f (2 * g))) (h₂ : CoreArithmeticEchelonNs2 (2 * g + 1) (C.f (2 * g + 1)))
    (h₃ : CoreArithmeticEchelonNs2 (4 * g + 2) (C.polynomial_rings_eq_lem_74 fun h => (b h : R))) (h₄ : CoreArithmeticEchelonNs2 (4 * g + 3) (C.polynomial_rings_eq_lem_74 fun h => (b' h : R)))
    (h₅ : ∀ F₁, IsCoeffMvpolyPolyEqZeroPred (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ →
      CoreArithmeticEchelonNs2 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)))
    (h₆ : ∀ F₂, IsCoeffMvpolyPolyEqZeroPred (4 * g + 2) (4 * g + 3) (C.polynomial_rings_eq_lem_74 fun h => (b h : R)) (C.polynomial_rings_eq_lem_74 fun h => (b' h : R)) F₂ →
      ∀ y : R⸨X⸩, CoreArithmeticEchelonNs2 (4 * g ^ 2 - 1) y →
      CoreArithmeticEchelonNs2 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.polynomial_rings_eq_lem_74 fun h => (b h : R), C.polynomial_rings_eq_lem_74 fun h => (b' h : R)] (pderiv 1 F₂) +
        y * C.f (12 * (4 * g ^ 2 - 1) + 1)))
    (ν : RingSeminorm R) (hν : ν 1 ≤ 1) (n : ℕ) (hn : 10000 * g ^ 4 ≤ ex^[n] g)
    (hf : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, AbelianHeightsNs314 ν (ex^[n] g) (C.f j)) (ht : ν t ≤ 2 ^ ex^[n] g)
    (hb : ∀ h, b h ≤ ex^[n] g) (hb' : ∀ h, b' h ≤ ex^[n] g) :
    ν d ≤ 2 ^ ex^[n + 40] g := by
  obtain ⟨F₁, F₂, F₃, y, hF₁, hF₂, rfl, h_step_hyp_11274, rfl⟩ := hd
  set s₀ := ex^[n] g with hs₀
  set s₁ := ex s₀ with hs₁
  have hg2 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h_le_hyp_4210 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h_le_hyp_5674 : 10000 ≤ s₀ := by omega
  have matrix_linear_le_lem_662 : s₀ ≤ s₁ := combinatorics_graph_le_lem_1586 (Nat.zero_le 1) s₀
  have h_dvd_hyp_98 : 8 * s₀ ≤ s₁ := polynomial_rings_le_lem_410 (by omega)
  have hM : 4 * g + 3 ≤ 12 * (4 * g ^ 2 - 1) + 1 := by omega
  have hf₁ : ∀ j ≤ 12 * (4 * g ^ 2 - 1) + 1, AbelianHeightsNs314 ν s₁ (C.f j) := fun j hj => artin_galois_le_lem_50 val_fld_5762 hν (hf j hj) matrix_linear_le_lem_662
  have hfb : AbelianHeightsNs314 ν s₁ (C.polynomial_rings_eq_lem_74 fun h => (b h : R)) :=
    artin_galois_le_lem_50 val_fld_5762 hν (polynomial_rings_eq_lem_5486 val_fld_5762 hν (by omega) (by omega) b hb (fun j hj => hf j (by omega))) h_dvd_hyp_98
  have h_ne_zero_hyp_184 : AbelianHeightsNs314 ν s₁ (C.polynomial_rings_eq_lem_74 fun h => (b' h : R)) :=
    artin_galois_le_lem_50 val_fld_5762 hν (polynomial_rings_eq_lem_5486 val_fld_5762 hν (by omega) (by omega) b' hb' (fun j hj => hf j (by omega))) h_dvd_hyp_98
  have h_coprime_eq_hyp_6 : (2 * g).Coprime (2 * g + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₁ : 2 * g * (2 * g + 1) ≤ s₁ := by
    have : 2 * g * (2 * g + 1) = 4 * g ^ 2 + 2 * g := by ring
    omega
  have h_step_hyp_1212 : AbelianHeightsNs314 ν s₁ (C.f (2 * g)) := hf₁ (2 * g) (by omega)
  have h_step_hyp_186 : AbelianHeightsNs314 ν s₁ (C.f (2 * g + 1)) := hf₁ (2 * g + 1) (by omega)
  have hc₁ := ((val_fld_3016 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) h_coprime_eq_hyp_6 h₁ h₂).2 F₁ hF₁).2.2 ν s₁ hν
    h_step_hyp_1212 h_step_hyp_186 hab₁
  have hy₀ := deriv_prop_of_mvpoly_poly_lem_14 val_fld_5762 hν ((tot_deg_le_of_mvpoly_poly_lem_30 (by omega) hF₁.1).trans (by omega)) hc₁
    h_step_hyp_1212 h_step_hyp_186
  have h_le_hyp_6042 : s₀ ≤ ex^[6] s₁ := matrix_linear_le_lem_662.trans (combinatorics_graph_le_lem_1586 (Nat.zero_le 6) s₁)
  have h_le_hyp_11184 : 2 * ex^[6] s₁ ≤ ex^[7] s₁ := by
    rw [show ex^[7] s₁ = ex (ex^[6] s₁) from Function.iterate_succ_apply' ex 6 s₁]
    exact polynomial_rings_le_lem_410 (by omega)
  have hy : AbelianHeightsNs314 ν (ex^[7] s₁) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) :=
    artin_galois_le_lem_50 val_fld_5762 hν (((val_fld_5762 R ν hν).2.1 _ _ hy₀).2.2.2.1 t
      (ht.trans (pow_le_pow_right₀ (by norm_num) h_le_hyp_6042))) h_le_hyp_11184
  have h_coprime_eq_hyp : (4 * g + 2).Coprime (4 * g + 3) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  have hab₂ : (4 * g + 2) * (4 * g + 3) ≤ s₁ := by
    have : (4 * g + 2) * (4 * g + 3) = 16 * g ^ 2 + 20 * g + 6 := by ring
    omega
  have hc₂ := ((val_fld_3016 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) h_coprime_eq_hyp h₃ h₄).2 F₂ hF₂).2.2 ν s₁ hν
    hfb h_ne_zero_hyp_184 hab₂
  have hw₀ := deriv_prop_of_mvpoly_poly_lem_14 val_fld_5762 hν ((tot_deg_le_of_mvpoly_poly_lem_30 (by omega) hF₂.1).trans (by omega)) hc₂ hfb h_ne_zero_hyp_184
  have h_step_hyp_49128 : ex^[6] s₁ ≤ ex^[7] s₁ := combinatorics_graph_le_lem_1586 (by norm_num) s₁
  have h_le_hyp_4630 : s₁ ≤ ex^[7] s₁ := combinatorics_graph_le_lem_1586 (Nat.zero_le 7) s₁
  have h_eq_hyp_7878 : 2 * ex^[7] s₁ + 1 ≤ ex^[8] s₁ := by
    rw [show ex^[8] s₁ = ex (ex^[7] s₁) from Function.iterate_succ_apply' ex 7 s₁]
    have := polynomial_rings_le_lem_410 (c := 3) (x := ex^[7] s₁) (by omega)
    omega
  have mvpoly_poly_tot_deg_le_lem_206 := ((val_fld_5762 R ν hν).2.1 _ _ hy).2.2.2.2.1 _ (artin_galois_le_lem_50 val_fld_5762 hν (hf₁ _ le_rfl) h_le_hyp_4630)
  have hw : AbelianHeightsNs314 ν (2 * ex^[8] s₁) (aeval ![C.polynomial_rings_eq_lem_74 fun h => (b h : R), C.polynomial_rings_eq_lem_74 fun h => (b' h : R)] (pderiv 1 F₂) +
      t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)) :=
    artin_galois_le_lem_500 val_fld_5762 hν (by omega) (artin_galois_le_lem_50 val_fld_5762 hν hw₀ (h_step_hyp_49128.trans (by omega))) (artin_galois_le_lem_50 val_fld_5762 hν mvpoly_poly_tot_deg_le_lem_206 h_eq_hyp_7878)
  have h_le_hyp_30 : 2 * ex^[8] s₁ ≤ ex^[9] s₁ := by
    rw [show ex^[9] s₁ = ex (ex^[8] s₁) from Function.iterate_succ_apply' ex 8 s₁]
    exact polynomial_rings_le_lem_410 (by omega)
  set A := 4 * g ^ 2 - 1 with hA
  have h_ne_zero_hyp_1368 : 0 < A := by omega
  have h_coprime_hyp_36 : A.Coprime (13 * A + 1) := (Nat.coprime_mul_right_add_right A 1 13).2 (Nat.coprime_one_right _)
  have h_step_hyp_56996 := h₅ F₁ hF₁
  have h_lt_hyp_1256 := h₆ F₂ hF₂ _ h_step_hyp_56996
  have h_eq_hyp_1574 : s₁ ≤ ex^[9] s₁ := combinatorics_graph_le_lem_1586 (Nat.zero_le 9) s₁
  have h_step_hyp_39372 : A * (13 * A + 1) ≤ ex^[9] s₁ := by
    have e1 : A * (13 * A + 1) ≤ 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have e2 : 4 * g ^ 2 * (13 * (4 * g ^ 2) + 1) = 208 * g ^ 4 + 4 * g ^ 2 := by ring
    omega
  have hc₃ := ((val_fld_3016 R A (13 * A + 1) _ _ h_ne_zero_hyp_1368 (by omega) h_coprime_hyp_36 h_step_hyp_56996 h_lt_hyp_1256).2 F₃ h_step_hyp_11274).2.2 ν (ex^[9] s₁) hν
    (artin_galois_le_lem_50 val_fld_5762 hν hy (combinatorics_graph_le_lem_1586 (by norm_num) s₁)) (artin_galois_le_lem_50 val_fld_5762 hν hw h_le_hyp_30) h_step_hyp_39372 0
  refine hc₃.trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [polynomial_rings_eq_lem_12, hs₁, show ex s₀ = ex^[1] s₀ from rfl, polynomial_rings_eq_lem_12, hs₀, polynomial_rings_eq_lem_12]
  exact combinatorics_graph_le_lem_1586 (by omega) g

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.PolynomialRingsNs2136
