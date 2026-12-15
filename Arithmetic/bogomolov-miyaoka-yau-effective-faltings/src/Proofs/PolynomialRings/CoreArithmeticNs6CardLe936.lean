import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLe
import Proofs.CoreArithmetic.AllDegreesFormLogLe1510
import Proofs.AbelianHeights.AllDegreesFormLogLe490

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

namespace PolynomialRingsNs306

theorem card_le_lem_936 (r : ℕ) : Fintype.card (WittSubspaceNs76 r) ≤ Fintype.card (CoreArithmeticNs2806 r) := by
  simp only [CoreArithmeticNs2806, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem submodule_le_of_witt_mvpoly_lem (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ power_2 r * wittSubspaceDef_864 r + 1 := by
  simp only [power_2, wittSubspaceDef_864]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem card_le_lem_1032 (r : ℕ) (hr : 1 ≤ r) : Fintype.card (CoreArithmeticNs2806 r) ≤ wittSubspaceDef_764 r := by
  have hq := submodule_le_of_witt_mvpoly_lem r hr
  have core_arithmetic_eq_lem_23628 : (power_2 r * wittSubspaceDef_864 r + 1) ^ 2 ≤ wittSubspaceDef_764 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (power_2 r * wittSubspaceDef_864 r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (CoreArithmeticNs2806 r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [CoreArithmeticNs2806, WittSubspaceNs76, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem polynomial_rings_le_lem_984 (r : ℕ) (hr : 1 ≤ r) : 3 ≤ wittSubspaceDef_764 r := by
  have hq := submodule_le_of_witt_mvpoly_lem r hr
  have h1 : (power_2 r * wittSubspaceDef_864 r + 1) ^ 1 ≤ wittSubspaceDef_764 r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem polynomial_rings_le_lem_662 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : CoreArithmeticValuesNs x θ a b) :
    logNorm (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (a * b * (a + b)) 1).2
  have h2 := (PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F (a * b) (a + b)).1
  have h3 := (PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem polynomial_rings_le_lem_10 {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : CoreArithmeticValuesNs x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem polynomial_rings_le_lem_696 (t : ℕ) : ((IsConvexMeasureLePred64 t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [IsConvexMeasureLePred64]

theorem polynomial_rings_le_lem_174 (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((IsConvexMeasureLePred64 t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((IsConvexMeasureLePred64 t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((IsConvexMeasureLePred64 t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((IsConvexMeasureLePred64 t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [polynomial_rings_le_lem_696] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact core_arithmetic_eq_lem_1284
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have matrix_linear_eq_lem_662 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, matrix_linear_eq_lem_662]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans polynomial_rings_mem_of_mvpoly_poly_lem_170 hX
  have h_subset_hyp_160 : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have h_eq_hyp_2828 : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have h_supp_mem_hyp_60 : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have h_le_hyp_1048 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have linear_recurrence_eq_lem_486 := mul_nonneg ha hH
  have linear_recurrence_eq_lem_500 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have linear_recurrence_eq_lem_320 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem mvpoly_poly_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] {r : ℕ} (f : WittSubspaceNs76 r) :
    symbol p 2 f.computable_eq_lem_10 = ![symbol p 2 (X (.inl 0) : MvPolynomial (CoreArithmeticNs2806 r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (CoreArithmeticNs2806 r) ℤ) + symbol p 2 (X (.inl 1))] f.matrixDef_10 ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (CoreArithmeticNs2806 r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.matrixDef_10 := by
  simp only [WittSubspaceNs76.computable_eq_lem_10, WittSubspaceNs76.snd]
  generalize f.matrixDef_10 = j
  fin_cases j <;> simp [symbol]

theorem mvpoly_poly_eq_lem_1856 (h_step_hyp_40868 : ArtinGaloisNs432) {p : ℕ} [Fact p.Prime] {ι : Type} (B A : MvPolynomial (Fin 2) (AlgClosureLoc6 p))
    (z : ι → WittSubspaceNs46 p) (i j : ι) :
    ev (AlgClosureLoc6 p) (fun _ : ι => 2) z (mvpoly_poly_finrank_eq_zero_lem B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      mvpoly_poly_finrank_eq_zero_lem B A (z i) (z j) := by
  have core_arithmetic_eq_lem_15176 := (h_step_hyp_40868 p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (AlgClosureLoc6 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using core_arithmetic_eq_lem_15176 (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (AlgClosureLoc6 p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using core_arithmetic_eq_lem_15176 (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (AlgClosureLoc6 p)) (x y : ConvexMeasureNs280 p 2 ι),
      ev (AlgClosureLoc6 p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (AlgClosureLoc6 p) (fun _ : ι => 2) z x, ev (AlgClosureLoc6 p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (AlgClosureLoc6 p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (AlgClosureLoc6 p) (fun _ : ι => 2) z x, ev (AlgClosureLoc6 p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [mvpoly_poly_finrank_eq_zero_lem, matrix_linear_eq_lem_8932, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end PolynomialRingsNs306

open PolynomialRingsNs306 in
theorem polynomial_rings_le_lem_1124 : PolynomialRingsNs306 := by
  intro h_step_hyp_40868 hbase hcov h_eq_hyp_6184 E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ IsConvexMeasureLePred64 t := by simp only [IsConvexMeasureLePred64]; omega
  have h_mvpoly_poly_eq_hyp_2 : 3 ≤ wittSubspaceDef_764 (IsConvexMeasureLePred64 t) := polynomial_rings_le_lem_984 _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := log_le_lem_490 x
  have hL := log_le_lem_1510 F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((wittSubspaceDef_248 C t : ℕ) : ℝ) =
      (C (wittSubspaceDef_764 (IsConvexMeasureLePred64 t)) (wittSubspaceDef_764 (IsConvexMeasureLePred64 t)) : ℝ) + 40 * ((IsConvexMeasureLePred64 t : ℕ) : ℝ) ^ 2 := by
    simp [wittSubspaceDef_248]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := polynomial_rings_le_lem_174 t (AbcStatement.ht x) (AbcStatement.logarithmicRadical x) (discrFinrankLogDef_4 F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : idealFinrankLogDef_2 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F) := by
    simp only [idealFinrankLogDef_2]; norm_num
  have h_step_hyp_23906 : 0 ≤ idealFinrankLogDef_2 2 F := by rw [matrix_linear_exists_of_mvpoly_poly_lem_80]; positivity
  obtain ⟨c, h_cont_hyp_188, hcz, hadm⟩ := hcov F x _ a b (IsConvexMeasureLePred64 t) hr hb (by rw [matrix_linear_exists_of_mvpoly_poly_lem_80]; linarith) h2 h3
  have h_ne_zero_hyp_2022 := polynomial_rings_le_lem_10 hb
  obtain ⟨p, hp, σ, u, hu, h_mem_hyp_2508, h_eq_hyp_3408, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hC _ h_mvpoly_poly_eq_hyp_2 F (CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t)) (WittSubspaceNs76 (IsConvexMeasureLePred64 t))
    (Fin 6 → Fin (power_2 (IsConvexMeasureLePred64 t) * wittSubspaceDef_864 (IsConvexMeasureLePred64 t) + 1)) _ c (a * b * (a + b))
    (card_le_lem_1032 _ (by omega)) (le_trans (card_le_lem_936 _) (card_le_lem_1032 _ (by omega)))
    (le_trans (card_le_lem_936 _) (card_le_lem_1032 _ (by omega)))
    (by simp [Fintype.card_fun, wittSubspaceDef_764]) le_rfl hb.eq.2
    (by
      rw [h_cont_hyp_188]
      have hK : (3 : ℝ) ≤ wittSubspaceDef_764 (IsConvexMeasureLePred64 t) := by exact_mod_cast h_mvpoly_poly_eq_hyp_2
      nlinarith [polynomial_rings_le_lem_662 hb])
    (by rw [h_cont_hyp_188]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, h_le_hyp_1738, hframe, hnz⟩ := h_eq_hyp_6184 p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul h_mem_hyp_2508
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : WittSubspaceNs76 (IsConvexMeasureLePred64 t), mvpoly_poly_finrank_eq_zero_lem (B i f.matrixDef_10) (A i f.matrixDef_10) (symbol p 2 f.computable_eq_lem_10) (symbol p 2 f.snd) =
      mvpoly_poly_finrank_eq_zero_lem (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (CoreArithmeticNs2806 (IsConvexMeasureLePred64 t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := mvpoly_poly_eq_of_prime_lem_12 p f
    rw [e1, e2]
    exact hframe _ _ _ i f.matrixDef_10
  have witt_subspace_eq_zero_lem_174 := matrix_linear_eq_of_mvpoly_poly_lem_12 _ (hadm p h_eq_hyp_3408 (B i) (A i) _ (fun v => h_le_hyp_1738 i v) hP)
  rw [map_pow, mvpoly_poly_eq_lem_1856 h_step_hyp_40868] at witt_subspace_eq_zero_lem_174
  exact hi (pow_eq_zero_iff (by simp [power_2]; omega) |>.mp witt_subspace_eq_zero_lem_174)

end Arithmetic2.Flat.CoreArithmeticNs6
