module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
namespace PolynomialRingsNs1184
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518

variable {n : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1048 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem poly_deriv_eq_of_mvpoly_lem_8 {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def mvpolyPolyMvpolyDef_442 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def mvpolyPolyMvpolyDef_170 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * mvpolyPolyMvpolyDef_442 H i (mvpolyPolyMvpolyDef_170 H i k) -
      C (2 * k : ℤ) * mvpolyPolyMvpolyDef_170 H i k * mvpolyPolyMvpolyDef_442 H i (pderiv none H)

private theorem deriv_eq_of_mvpoly_poly_lem_186 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (mvpolyPolyMvpolyDef_442 H i P) := by
  have h0 := deriv_sum_eq_of_mvpoly_poly_lem_2 D z y i hz H
  rw [hH, map_zero] at h0
  rw [deriv_sum_eq_of_mvpoly_poly_lem_2 D z y i hz P, mvpolyPolyMvpolyDef_442, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem polynomial_rings_eq_lem_6482 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem deriv_eq_of_mvpoly_poly_lem_34 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (mvpolyPolyMvpolyDef_170 H i k) := by
  induction k with
  | zero => simp [mvpolyPolyMvpolyDef_170]
  | succ k ih =>
    have e1 := deriv_eq_of_mvpoly_poly_lem_186 D z y i hz hH (mvpolyPolyMvpolyDef_170 H i k)
    have e2 := deriv_eq_of_mvpoly_poly_lem_186 D z y i hz hH (pderiv none H)
    have matrix_linear_eq_lem_9940 := polynomial_rings_eq_lem_6482 D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have matrix_linear_eq_lem_662 : D (aeval (fun o : Option (Fin n) => o.elim y z) (mvpolyPolyMvpolyDef_170 H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', mvpolyPolyMvpolyDef_170, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at matrix_linear_eq_lem_662 ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * matrix_linear_eq_lem_662 -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * matrix_linear_eq_lem_9940

private theorem tot_deg_le_of_mvpoly_poly_lem_242 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ mvpolyPolySuppDef_48 R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [coeff_nat_deg_mem_of_mvpoly_poly_lem_12 R]
  have h_abs_hyp_36 : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        mvpolyPolySuppDef_48 (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (mvpoly_poly_le_lem_272 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := log_card_sum_le_lem_2 _ _ h_abs_hyp_36
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem tot_deg_le_of_mvpoly_poly_lem_40 {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (diff_deriv_eq_lem_12 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyPolySuppDef_48 (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : mvpolyPolySuppDef_48 P ≤ M) :
    (mvpolyPolyMvpolyDef_442 H i P).totalDegree ≤ a + 2 * g ∧
      mvpolyPolySuppDef_48 (mvpolyPolyMvpolyDef_442 H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ mvpolyPolySuppDef_48 (pderiv o P) ≤ a * M := fun o =>
    ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 P o).trans ha, (deriv_tot_deg_le_of_mvpoly_poly_lem_8 P o).trans (Nat.mul_le_mul ha hM)⟩
  have h_abs_hyp_36 : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      mvpolyPolySuppDef_48 (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (diff_deriv_eq_lem_12 o').1),
      (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul (hp o).2 (diff_deriv_eq_lem_12 o').2)⟩
  unfold mvpolyPolyMvpolyDef_442
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (h_abs_hyp_36 _ _).1 ((totalDegree_neg _).le.trans (h_abs_hyp_36 _ _).1)),
    (mvpoly_poly_supp_le_lem_46 _ _).trans ?_⟩
  rw [mvpoly_poly_supp_le_lem_90]
  have h1 := (h_abs_hyp_36 (some i) none).2
  have h2 := (h_abs_hyp_36 none (some i)).2
  omega

private theorem tot_deg_le_of_mvpoly_poly_lem_52 {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (diff_deriv_eq_lem_12 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyPolySuppDef_48 (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (mvpolyPolyMvpolyDef_170 H i k).totalDegree ≤ 1 + 4 * g * k ∧
      mvpolyPolySuppDef_48 (mvpolyPolyMvpolyDef_170 H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [mvpolyPolyMvpolyDef_170, X, mvpoly_poly_supp_eq_zero_lem_6]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨core_arithmetic_eq_lem_3242, hn1⟩ := tot_deg_le_of_mvpoly_poly_lem_40 i diff_deriv_eq_lem_12 ha hM
    obtain ⟨has_deriv_eq_lem_62, hn2⟩ := tot_deg_le_of_mvpoly_poly_lem_40 i diff_deriv_eq_lem_12 (diff_deriv_eq_lem_12 none).1 (diff_deriv_eq_lem_12 none).2
    have h_lt_hyp_1728 : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : mvpolyPolySuppDef_48 (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]; omega
    have h_eq_hyp_7304 : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [mvpolyPolyMvpolyDef_170, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (diff_deriv_eq_lem_12 none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (mvpolyPolyMvpolyDef_170 H i k))
        nlinarith
    · have hN := (mvpoly_poly_supp_le_lem_46 _ _).trans (add_le_add ((mvpoly_poly_le_lem_272 _ _).trans
        (Nat.mul_le_mul (diff_deriv_eq_lem_12 none).2 hn1)) ((mvpoly_poly_supp_le_lem_90 _).le.trans ((mvpoly_poly_le_lem_272 _ _).trans
          (Nat.mul_le_mul ((mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have val_fld_5644 : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h_lt_hyp_1728)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [val_fld_5644]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end PolynomialRingsNs1184

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 PolynomialRingsNs1184 in
theorem polynomial_rings_eq_lem_6784 : PolynomialRingsNs1184 := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with h_step_hyp_47006
  have h_le_hyp_8184 : optionEquivLeft ℤ (Fin n) H = W := by simp [h_step_hyp_47006]
  have zmodDef_48 : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := polynomial_rings_eq_of_mvpoly_poly_lem_1048 z y
  have h_ne_zero_hyp_280 : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [zmodDef_48, h_le_hyp_8184]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = mvpolyPolyDef_778 z y W.derivative := by
    rw [zmodDef_48, poly_deriv_eq_of_mvpoly_lem_8, h_le_hyp_8184]; rfl
  have h_ne_zero_hyp_604 : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have h_step_hyp_60686 := tot_deg_le_of_mvpoly_poly_lem_242 (R := H) (h_le_hyp_8184 ▸ hW)
  have diff_deriv_eq_lem_12 : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mvpolyPolySuppDef_48 (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 H o).trans h_step_hyp_60686.1, (deriv_tot_deg_le_of_mvpoly_poly_lem_8 H o).trans (by
      calc H.totalDegree * mvpolyPolySuppDef_48 H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (h_step_hyp_60686.1.trans Nat.lt_two_pow_self.le) h_step_hyp_60686.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : Bounded2 (4 * g) (pderiv none H) := ⟨(diff_deriv_eq_lem_12 none).1.trans (by omega), (diff_deriv_eq_lem_12 none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have h_le_hyp_1850 : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := tot_deg_le_of_mvpoly_poly_lem_52 (n := n) i diff_deriv_eq_lem_12 k
  refine ⟨⟨mvpolyPolyMvpolyDef_170 H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith [hB.1]) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ h_ne_zero_hyp_604, by rw [map_pow]; exact deriv_eq_of_mvpoly_poly_lem_34 (D i) z y i hz h_ne_zero_hyp_280 k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end Arithmetic2.DivisorialModels
