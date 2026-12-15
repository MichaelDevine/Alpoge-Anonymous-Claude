import Proofs.WittSubspace.DCarryWittMvpolyPoly

noncomputable section
namespace Arithmetic2.IntegralPoints.CombinatoricsGraphNs26
open MvPolynomial
open Arithmetic2.D (wittPrimeDef_28 wittMvpolyPolyDef_84 mvpolyPolyDef_518)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def WittSubspaceCarryNs2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map wittPrimeDef_28 f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) f).coeff 0 = mvpolyPolyDef_518 K (MvPolynomial.map wittPrimeDef_28 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) f).coeff 1 =
      ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f) ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittPrimeDef_28 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_28 f)

omit [CharP K p] in
theorem witt_eq_lem_12 (e : ℕ) : WittSubspaceCarryNs2 p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem witt_coeff_eq_lem_96 (c : WittVector p K) : WittSubspaceCarryNs2 p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvpolyPolyDef_518, rename_C]
    rfl
  · simp [mvpolyPolyDef_518, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem witt_mvpoly_poly_lt_lem_6 (i : Fin 3) : WittSubspaceCarryNs2 p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [wittMvpolyPolyDef_84, mvpolyPolyDef_518]
  · fin_cases i <;> simp [wittMvpolyPolyDef_84, mvpolyPolyDef_518, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem WittSubspaceCarryNs2.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittSubspaceCarryNs2 p K ω e g)
    (hh : WittSubspaceCarryNs2 p K ω e h) : WittSubspaceCarryNs2 p K ω e (g + h) := by
  obtain ⟨hg0, C1, val_fld_5610, hg1, hg2, hg3⟩ := hg
  obtain ⟨infPlaceFinPlaceDiscrDef, ArtinGaloisNs674, val_fld_1540, h_step_hyp_26740, h_log_height_hyp, h_log_height_eq_hyp_6⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add infPlaceFinPlaceDiscrDef,
    C1 + ArtinGaloisNs674 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map wittPrimeDef_28 g, MvPolynomial.map wittPrimeDef_28 h]
      (D.wittMvpolyPolyDef_12 p), ?_, ?_, ?_, ?_⟩
  · exact (val_fld_5610.add val_fld_1540).add (D.weighted_homog_prop_of_mvpoly_poly_lem_10 (D.mvpoly_poly_eq_lem_852 p) hg0 infPlaceFinPlaceDiscrDef)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_step_hyp_26740, map_add, map_add]
  · rw [eval₂_add, D.coeff_eq_of_witt_prime_lem_2, hg1, h_step_hyp_26740, hg2, h_log_height_hyp, map_add (MvPolynomial.map wittPrimeDef_28), ← D.witt_subspace_eq_of_mvpoly_poly_lem_446]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map wittPrimeDef_28), map_add, map_add, hg3, h_log_height_eq_hyp_6, D.deriv_eq_of_mvpoly_poly_lem_134,
      D.mvpoly_poly_deriv_eq_lem_194, D.mvpoly_poly_deriv_eq_lem_10]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem WittSubspaceCarryNs2.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittSubspaceCarryNs2 p K ω e₁ g)
    (hh : WittSubspaceCarryNs2 p K ω e₂ h) : WittSubspaceCarryNs2 p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, val_fld_5610, hg1, hg2, hg3⟩ := hg
  obtain ⟨infPlaceFinPlaceDiscrDef, ArtinGaloisNs674, val_fld_1540, h_step_hyp_26740, h_log_height_hyp, h_log_height_eq_hyp_6⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul infPlaceFinPlaceDiscrDef,
    MvPolynomial.map wittPrimeDef_28 g ^ p * ArtinGaloisNs674 + MvPolynomial.map wittPrimeDef_28 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have linear_recurrence_eq_lem_486 := (hg0.pow p).mul val_fld_1540
    have linear_recurrence_eq_lem_500 := (infPlaceFinPlaceDiscrDef.pow p).mul val_fld_5610
    have abelianHeightsDef_260 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have complexAnalyticDef_38 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [abelianHeightsDef_260] at linear_recurrence_eq_lem_486
    rw [complexAnalyticDef_38] at linear_recurrence_eq_lem_500
    exact linear_recurrence_eq_lem_486.add linear_recurrence_eq_lem_500
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_step_hyp_26740, map_mul, map_mul]
  · rw [eval₂_mul, D.coeff_eq_lem_14, hg1, h_step_hyp_26740, hg2, h_log_height_hyp]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map wittPrimeDef_28)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_log_height_eq_hyp_6, mul_zero, add_zero]
    rw [add_pow_char]
    have deriv_coeff_nat_deg_le_lem_6 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [deriv_coeff_nat_deg_le_lem_6]
    ring

theorem WittSubspaceCarryNs2.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : WittSubspaceCarryNs2 p K ω e g) (n : ℕ) :
    WittSubspaceCarryNs2 p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_coeff_eq_lem_96 (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem witt_subspace_prop_of_witt_lem_44 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    WittSubspaceCarryNs2 p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (witt_coeff_eq_lem_96 c).mul ((((witt_mvpoly_poly_lt_lem_6 0).pow _).mul ((witt_mvpoly_poly_lt_lem_6 1).pow _)).mul ((witt_mvpoly_poly_lt_lem_6 2).pow _))

theorem witt_subspace_prop_of_witt_mvpoly_lem_26 {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : WittSubspaceCarryNs2 p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (WittSubspaceCarryNs2 p K ω e) (fun _ _ h1 h2 => h1.add h2) (witt_eq_lem_12 e) ?_
  intro m hm
  have hm' := witt_subspace_prop_of_witt_lem_44 (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end Arithmetic2.IntegralPoints.CombinatoricsGraphNs26
