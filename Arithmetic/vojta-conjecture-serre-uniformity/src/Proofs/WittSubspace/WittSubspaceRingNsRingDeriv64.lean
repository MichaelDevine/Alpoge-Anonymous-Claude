import Proofs.PolynomialRings.IntegralPointsArtinGaloisStruct12
import Proofs.MatrixLinear.DDerivativeMvpolyPolyDeriv
import Proofs.PolynomialRings.DBoxPolynomialRingsEq
import Proofs.MatrixLinear.DRingMatrixLinearEq
import Proofs.MatrixLinear.DMatrixCoeffEq

noncomputable section
namespace Arithmetic2.IntegralPoints.WittSubspaceRingNs
open NumberField Polynomial PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)

section Ring
variable {R : Type} [CommRing R]

def derivDef_64 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.polynomial_rings_prop_lem_1318 G

theorem witt_subspace_eq_lem_3198 {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (norm_integral_eq_of_measurable_lem G H).map f = norm_integral_eq_of_measurable_lem (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.matrix_linear_eq_lem_9520 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem artin_galois_eq_lem_7714 {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : WittSubspaceNs8 a N G) : WittSubspaceNs8 a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem witt_subspace_eq_lem_2606 {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem deriv_eq_lem_460 {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (derivDef_64 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.polynomial_rings_prop_lem_1318 (G.map (mapRingHom f)) := by
  rw [derivDef_64, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.matrix_linear_eq_lem_5834]

theorem deriv_coeff_nat_deg_le_lem_10 {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem coeff_nat_deg_le_lem_78 {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) (i : ℕ) :
    ((D.polynomial_rings_prop_lem_1318 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.poly_deriv_supp_eq_lem_4]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem coeff_nat_deg_le_lem_84 {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) (l i : ℕ) :
    ((derivDef_64 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [derivDef_64, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (coeff_nat_deg_le_lem_78 hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (deriv_coeff_nat_deg_le_lem_10 hG i)

theorem nat_deg_le_lem_114 {a N : ℕ} {G : R[X][X]} (hG : WittSubspaceNs8 a N G) (l : ℕ) :
    (derivDef_64 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.CoreArithmeticDerivNs.polynomial_rings_prop_lem_1318 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem coeff_sum_mem_of_nat_deg_lem_24 {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have h_lt_hyp_1256 : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem mvpoly_poly_eq_lem_2266 {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

theorem exp_le_lem_90 {v : 𝓞 F} {b : ℝ} (h : logHeightFinrankDef_2 v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (logHeightFinrankDef_2 v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem log_exp_le_lem_52 {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : logHeightFinrankDef_2 v ≤ b := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : logHeightFinrankDef_2 (x * y) ≤ logHeightFinrankDef_2 x + logHeightFinrankDef_2 y := D.log_le_lem_252 x y

theorem witt_subspace_eq_zero_lem_246 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  unfold WittSubspaceNs70.logHeightFinrankDef_2
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem abs_le_lem_486 (x : 𝓞 F) (k : ℕ) : logHeightFinrankDef_2 (x ^ k) ≤ k * logHeightFinrankDef_2 x := by
  induction k with
  | zero => rw [pow_zero, witt_subspace_eq_zero_lem_246]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [polynomial_rings_le_lem_316 (x ^ k) x]

theorem exp_le_lem_8 {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : AbelianHeightsNs314 G Λ) : D.PolynomialRingsBoxNs G (Real.exp Λ) :=
  fun e => exp_le_lem_90 (h e.1 e.2)

theorem witt_subspace_eq_of_exp_lem_2 {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.PolynomialRingsBoxNs G (Real.exp Λ)) : AbelianHeightsNs314 G Λ :=
  fun i j => log_exp_le_lem_52 hΛ (h (i, j))

theorem witt_subspace_prop_lem_842 {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.PolynomialRingsBoxNs P B) :
    D.PolynomialRingsBoxNs ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.polynomialRingsDef_182 ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.polynomialRingsDef_182 P (i, j) := by
    unfold D.polynomialRingsDef_182
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.polynomialRingsDef_182 P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.polynomialRingsDef_182 P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem deriv_prop_of_log_lem {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : WittSubspaceNs8 a N G) (hB : AbelianHeightsNs314 G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    AbelianHeightsNs314 (derivDef_64 l G) (2 * Λ + ArtinGaloisStruct12 a N 1) ∧ AbelianHeightsNs314 (derivative G) (2 * Λ + ArtinGaloisStruct12 a N 1) ∧
      AbelianHeightsNs314 G (2 * Λ + ArtinGaloisStruct12 a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : ArtinGaloisStruct12 a N 1 = 30 * a * N ^ 2 := by simp [ArtinGaloisStruct12]
  have h_le_hyp_4398 : (N : ℝ) ≤ ArtinGaloisStruct12 a N 1 := by rw [hb]; nlinarith
  have h_le_hyp_15212 : ((a * N : ℕ) : ℝ) ≤ ArtinGaloisStruct12 a N 1 := by push_cast; rw [hb]; nlinarith
  have polynomial_rings_eq_lem_496 : 0 ≤ ArtinGaloisStruct12 a N 1 := by rw [hb]; positivity
  have hbe : ArtinGaloisStruct12 a N 1 ≤ Real.exp (ArtinGaloisStruct12 a N 1) := by linarith [Real.add_one_le_exp (ArtinGaloisStruct12 a N 1)]
  have val_fld_2826 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have h_step_hyp_4140 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have matrix_linear_eq_lem_5150 : Real.exp (2 * Λ + ArtinGaloisStruct12 a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (ArtinGaloisStruct12 a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have h_eq_hyp_8132 : 0 ≤ 2 * Λ + ArtinGaloisStruct12 a N 1 := by linarith
  have hC := exp_le_lem_8 hB
  have prod_prop_lem : D.CoreArithmeticDerivNs N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have h_step_hyp_12012 := D.PolynomialRingsBoxNs.mvpoly_poly_deriv_mem_lem prod_prop_lem hC
  have h_step_hyp_60940 := D.PolynomialRingsBoxNs.polynomial_rings_prop_lem_1318 prod_prop_lem hC
  have hH := (witt_subspace_prop_lem_842 l h_step_hyp_12012).core_arithmetic_prop_lem_12 h_step_hyp_60940
  have h_mem_hyp_680 : 1 ≤ Real.exp (ArtinGaloisStruct12 a N 1) := Real.one_le_exp polynomial_rings_eq_lem_496
  have h_step_hyp_4904 : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨witt_subspace_eq_of_exp_lem_2 h_eq_hyp_8132 (hH.mono ?_), witt_subspace_eq_of_exp_lem_2 h_eq_hyp_8132 (h_step_hyp_12012.mono ?_), witt_subspace_eq_of_exp_lem_2 h_eq_hyp_8132 (hC.mono ?_)⟩
  · rw [matrix_linear_eq_lem_5150]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * ArtinGaloisStruct12 a N 1 * Real.exp Λ := by
      have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_4398 h_ne_zero_hyp_608]
    have h2 : ((l : ℝ) + 1) * ArtinGaloisStruct12 a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (ArtinGaloisStruct12 a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [matrix_linear_eq_lem_5150]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (ArtinGaloisStruct12 a N 1) := by nlinarith
    nlinarith
  · rw [matrix_linear_eq_lem_5150]
    nlinarith

end ConvexMeasureNs2232

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem witt_subspace_ne_zero_of_witt_prime_lem {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.wittPrimeDef_28 (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : AlgClosureLoc6 p) = 0 := by
    have := congrArg (D.wittPrimeDef_28.comp σ) core_arithmetic_eq_lem_15176
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (AlgClosureLoc6 p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem exp_le_lem_402 {c e Λ L MatrixLinearNs260 : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (h_step_hyp_36432 : MatrixLinearNs260 = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + MatrixLinearNs260) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (MatrixLinearNs260 + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have h_step_hyp_48370 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have h_le_hyp_2034 : 120 ≤ 30 * c * e := by nlinarith
  have h_le_hyp_10608 : 0 ≤ MatrixLinearNs260 := by rw [h_step_hyp_36432]; exact mul_nonneg (by positivity) (by linarith)
  have h_step_hyp_60490 : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have val_fld_5822 : 1 ≤ T := by linarith
  have polynomial_rings_eq_lem_496 : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have core_arithmetic_prop_lem_2620 : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have h_le_hyp_6692 : MatrixLinearNs260 ≤ 3 * b ^ 5 * T := by
    rw [h_step_hyp_36432]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 core_arithmetic_prop_lem_2620 (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have h_le_hyp_14844 : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have h_le_hyp_1954 : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have h_le_hyp_6836 : 0 < b ^ 8 := pow_pos polynomial_rings_eq_lem_496 8
  have h_le_hyp_4154 : 0 < b ^ 6 := pow_pos polynomial_rings_eq_lem_496 6
  have core_arithmetic_le_lem_5828 : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 h_le_hyp_6836.le
  have matrix_linear_eq_lem_10522 : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this h_le_hyp_4154.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + MatrixLinearNs260) ≤ b ^ 10 * T := by
    have h1 : 1 + MatrixLinearNs260 ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul h_step_hyp_48370 this (by positivity) polynomial_rings_eq_lem_496.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + MatrixLinearNs260) = 50 * (e * (c + 1) ^ 2) * (1 + MatrixLinearNs260) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_5828 (by linarith)
  have matrix_linear_le_lem_2088 : e * Λ ≤ b ^ 10 * T := by nlinarith
  have matrix_linear_lt_lem_352 : e * (MatrixLinearNs260 + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : MatrixLinearNs260 + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (MatrixLinearNs260 + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul h_step_hyp_48370 h1 (by linarith) polynomial_rings_eq_lem_496.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_10522 (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (MatrixLinearNs260 + c * L + (c + 1)) = e * (MatrixLinearNs260 + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end Arithmetic2.IntegralPoints.WittSubspaceRingNs
