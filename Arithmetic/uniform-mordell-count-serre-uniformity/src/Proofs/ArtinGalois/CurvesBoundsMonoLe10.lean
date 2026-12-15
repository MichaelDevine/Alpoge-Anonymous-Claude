module
public import Proofs.ArtinGalois.CurvesLogStruct42
public import Proofs.ArtinGalois.CurvesDifferentiationPolynomialRings74
public import Proofs.AbelianHeights.CurvesStepDerivCoeffLt

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section Bounds

private lemma mono_le_lem_10 : Monotone artinGaloisDef_1062 := fun a b h => by
  unfold artinGaloisDef_1062
  exact Nat.pow_le_pow_left (by omega) 4

private lemma artin_galois_le_lem_3120 (x : ℕ) : x + 1 ≤ artinGaloisDef_1062 x := by
  unfold artinGaloisDef_1062
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma combinatorics_graph_le_lem_1766 (g : ℕ) :
    IsAbsLePred168 g (polynomialRingsDef_74 g) ≤ artinGaloisDef_1062^[4] (g + 1) := by
  have h4 : artinGaloisDef_1062^[4] (g + 1) =
      artinGaloisDef_1062 (artinGaloisDef_1062 (artinGaloisDef_1062 (artinGaloisDef_1062 (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = artinGaloisDef_1062 (artinGaloisDef_1062 (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : artinGaloisDef_1062 g ≤ artinGaloisDef_1062 (g + 1) := mono_le_lem_10 (by omega)
  have h_lt_hyp_96 : artinGaloisDef_1062 g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (artin_galois_le_lem_3120 _))
  have hrR : artinGaloisDef_1062 (artinGaloisDef_1062 g) ≤ R := by
    rw [hR]
    exact mono_le_lem_10 hs1
  have h_eq_hyp_9244 : g + 2 ≤ R := by
    rw [hR]
    exact (artin_galois_le_lem_3120 (g + 1)).trans ((Nat.le_succ _).trans (artin_galois_le_lem_3120 _))
  have hR1 : 1 ≤ R := by omega
  have h_le_hyp_13582 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : polynomialRingsDef_74 g ≤ R ^ 3 := by
    unfold polynomialRingsDef_74
    calc artinGaloisDef_1062 (artinGaloisDef_1062 g) * artinGaloisDef_1062 g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR h_lt_hyp_96) h_eq_hyp_9244
      _ = R ^ 3 := by ring
  unfold IsAbsLePred168
  have hx : g + polynomialRingsDef_74 g + 1 ≤ 3 * R ^ 3 := by omega
  have deriv_coeff_nat_deg_le_lem_6 : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + polynomialRingsDef_74 g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) deriv_coeff_nat_deg_le_lem_6
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = artinGaloisDef_1062 (artinGaloisDef_1062 R) := by unfold artinGaloisDef_1062; ring

end Bounds

section ConvexMeasureNs2232
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private lemma artin_galois_le_lem_326 (P : F[X][X]) : 0 ≤ height_2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end ConvexMeasureNs2232

theorem artin_galois_le_lem_1840 : IsArtinGaloisEqPred1494 := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD IsPolyCoeffNatDegLePred6 hH hf m
  have h_ne_zero_hyp_280 : 0 ≤ H := (artin_galois_le_lem_326 P).trans hH
  have core_arithmetic_le_of_exp_norm_lem := log_prop_lem_38 hD h_ne_zero_hyp_280 hf (artin_galois_prop_lem_2918 hinv hP hD IsPolyCoeffNatDegLePred6 hH) m
  have hle := combinatorics_graph_le_lem_1766 g
  refine artin_galois_prop_lem_2054 core_arithmetic_le_of_exp_norm_lem (Nat.mul_le_mul_right _ hle) ?_
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (IsAbsLePred168 g (polynomialRingsDef_74 g) : ℝ) ≤ (artinGaloisDef_1062^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end Corollaries.Curves
