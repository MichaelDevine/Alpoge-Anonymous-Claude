import Proofs.WittSubspace.ExplicitBoundsCarryWittMvpolyPoly
import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section
namespace ExplicitBounds.Curves
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_250 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    IsWittSubspaceLtPred K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![IsWittSubspaceLtPred K g, IsWittSubspaceLtPred K h] c :=
  witt_subspace_eq_of_mvpoly_poly_lem_300 (IsWittSubspaceLtPred K).toRingHom c g h

private def WittSubspaceNs150 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map wittPrimeDef_8 f).IsWeightedHomogeneous (wittSubspaceDef_870 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (wittSubspaceDef_870 a) (p * e) ∧
    (eval₂ (WittVector.map C) (wittMvpolyPolyDef_50 p K) f).coeff 0 =
      IsWittSubspaceLtPred K (map wittPrimeDef_8 f) ∧
    (eval₂ (WittVector.map C) (wittMvpolyPolyDef_50 p K) f).coeff 1 =
      ∑ j, IsWittSubspaceLtPred K (pderiv j (map wittPrimeDef_8 f) ^ p) * X (j, 1) + IsWittSubspaceLtPred K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map wittPrimeDef_8 f) ^ p * X j ^ (p - 1) -
      map wittPrimeDef_8 f ^ (p - 1) * pderiv j (map wittPrimeDef_8 f)

private theorem witt_eq_lem_176 (e : ℕ) : WittSubspaceNs150 p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem witt_coeff_eq_lem_68 (c : WittVector p K) : WittSubspaceNs150 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [IsWittSubspaceLtPred, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, IsWittSubspaceLtPred, rename_C]
  rfl

private theorem witt_mvpoly_poly_lt_lem (i : Fin 3) : WittSubspaceNs150 p K a (wittSubspaceDef_870 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [wittMvpolyPolyDef_50, IsWittSubspaceLtPred], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [wittMvpolyPolyDef_50, IsWittSubspaceLtPred, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem WittSubspaceNs150.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : WittSubspaceNs150 p K a e g) (hh : WittSubspaceNs150 p K a e h) :
    WittSubspaceNs150 p K a e (g + h) := by
  obtain ⟨hg0, C1, val_fld_5610, hg1, hg2, hg3⟩ := hg
  obtain ⟨infPlaceFinPlaceDiscrDef, ArtinGaloisNs674, val_fld_1540, h_step_hyp_26740, h_log_height_hyp, h_log_height_eq_hyp_6⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add infPlaceFinPlaceDiscrDef,
    C1 + ArtinGaloisNs674 + eval₂Hom (Int.castRingHom _) ![map wittPrimeDef_8 g, map wittPrimeDef_8 h]
      (wittMvpolyPolyDef_12 p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (val_fld_5610.add val_fld_1540).add
      (weighted_homog_prop_of_mvpoly_poly_lem_10 (mvpoly_poly_eq_lem_852 p) hg0 infPlaceFinPlaceDiscrDef)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_step_hyp_26740, map_add, map_add]
  · rw [eval₂_add, coeff_eq_of_witt_prime_lem_2, hg1, h_step_hyp_26740, hg2, h_log_height_hyp, map_add (map wittPrimeDef_8),
      ← witt_subspace_eq_of_mvpoly_poly_lem_250]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map wittPrimeDef_8), map_add, map_add, hg3, h_log_height_eq_hyp_6, deriv_eq_of_mvpoly_poly_lem_134,
      mvpoly_poly_deriv_eq_lem_194, mvpoly_poly_deriv_eq_lem_10]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem WittSubspaceNs150.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : WittSubspaceNs150 p K a e₁ g) (hh : WittSubspaceNs150 p K a e₂ h) :
    WittSubspaceNs150 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, val_fld_5610, hg1, hg2, hg3⟩ := hg
  obtain ⟨infPlaceFinPlaceDiscrDef, ArtinGaloisNs674, val_fld_1540, h_step_hyp_26740, h_log_height_hyp, h_log_height_eq_hyp_6⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul infPlaceFinPlaceDiscrDef,
    map wittPrimeDef_8 g ^ p * ArtinGaloisNs674 + map wittPrimeDef_8 h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have linear_recurrence_eq_lem_486 := (hg0.pow p).mul val_fld_1540
    have linear_recurrence_eq_lem_500 := (infPlaceFinPlaceDiscrDef.pow p).mul val_fld_5610
    rw [smul_eq_mul, ← mul_add] at linear_recurrence_eq_lem_486
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at linear_recurrence_eq_lem_500
    exact linear_recurrence_eq_lem_486.add linear_recurrence_eq_lem_500
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_step_hyp_26740, map_mul, map_mul]
  · rw [eval₂_mul, coeff_eq_lem_14, hg1, h_step_hyp_26740, hg2, h_log_height_hyp]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have deriv_coeff_nat_deg_le_lem_6 (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map wittPrimeDef_8)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_log_height_eq_hyp_6, mul_zero, add_zero,
      add_pow_char]
    simp only [deriv_coeff_nat_deg_le_lem_6]
    ring

private theorem WittSubspaceNs150.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : WittSubspaceNs150 p K a e g) (n : ℕ) : WittSubspaceNs150 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_coeff_eq_lem_68 (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem witt_subspace_prop_of_witt_lem_36 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    WittSubspaceNs150 p K a (Finsupp.weight (wittSubspaceDef_870 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (wittSubspaceDef_870 a) m =
      0 + (m 0 * wittSubspaceDef_870 a 0 + m 1 * wittSubspaceDef_870 a 1 + m 2 * wittSubspaceDef_870 a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (witt_coeff_eq_lem_68 c).mul ((((witt_mvpoly_poly_lt_lem 0).pow _).mul ((witt_mvpoly_poly_lt_lem 1).pow _)).mul
    ((witt_mvpoly_poly_lt_lem 2).pow _))

theorem witt_mvpoly_poly_eq_lem_52 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (wittSubspaceDef_870 a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (wittSubspaceDef_870 a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K) f).coeff 0 =
        IsWittSubspaceLtPred K (MvPolynomial.map wittPrimeDef_8 f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K) f).coeff 1 =
        ∑ j, IsWittSubspaceLtPred K (MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_8 f) ^ p) *
          MvPolynomial.X (j, 1) + IsWittSubspaceLtPred K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_8 f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map wittPrimeDef_8 f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map wittPrimeDef_8 f) := by
  have key : WittSubspaceNs150 p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => WittSubspaceNs150.add) (witt_eq_lem_176 e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using witt_subspace_prop_of_witt_lem_36 (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end ExplicitBounds.Curves
