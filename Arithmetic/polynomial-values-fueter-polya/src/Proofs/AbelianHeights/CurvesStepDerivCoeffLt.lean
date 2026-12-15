module
public import Proofs.ArtinGalois.CurvesLogStruct42
public import Proofs.AbelianHeights.CurvesSpanAbelianHeightsSpan

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

namespace AbelianHeightsSpanNs

section h_step_hyp_25286
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem deriv_coeff_lt_lem_14 (p : F[X]) : polynomialRingsDef_130 (C p) = C (derivative p) := by
  ext1 i; rw [poly_deriv_supp_eq_lem_2, coeff_C, coeff_C]; split_ifs <;> simp

theorem deriv_coeff_lt_lem_4 (n : ℕ) (a : F[X]) : polynomialRingsDef_130 (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [poly_deriv_supp_eq_lem_2, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def derivAbsDef_8 (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  polynomialRingsDef_130 A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def derivAbsDef_12 (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => derivAbsDef_8 B R E m (derivAbsDef_12 B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem deriv_eq_lem_110 (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (polynomialRingsDef_130 A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, abelian_heights_le_lem_180, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [deriv_coeff_lt_lem_4, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      deriv_sum_eq_of_mvpoly_poly_lem_2 hD, nsmul_eq_mul]
    ring

theorem deriv_eq_lem_684 (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem abelian_heights_eq_lem_1760 (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (derivAbsDef_12 B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [derivAbsDef_12] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, deriv_eq_lem_110 hD, deriv_sum_eq_of_mvpoly_poly_lem_2 hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (deriv_eq_lem_684 B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', derivAbsDef_12, derivAbsDef_8]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (derivAbsDef_12 B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end h_step_hyp_25286

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem witt_subspace_prop_of_witt_poly_lem_4 {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : AbelianHeightsSpanNs2 z 1 (C B)) (hR : AbelianHeightsSpanNs2 z 1 (C R)) (hE : AbelianHeightsSpanNs2 z 1 E)
    (h_le_hyp_2858 : DegreeLe (C B) s) (derivDef_48 : DegreeLe (C R) s) (IsConvexMeasureEqPred148 : DegreeLe E s)
    (hA : AbelianHeightsSpanNs2 x N A) (dA : DegreeLe A d) :
    DegreeLe (derivAbsDef_8 B R E m A) (d + (s + s)) ∧
    AbelianHeightsSpanNs2 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (derivAbsDef_8 B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have h_step_hyp_32074 : DegreeLe (C (derivative B)) s := by rw [← deriv_coeff_lt_lem_14]; exact deriv_nat_deg_abs_eq_lem h_le_hyp_2858
  have h_step_hyp_62526 : DegreeLe (C (derivative R)) s := by rw [← deriv_coeff_lt_lem_14]; exact deriv_nat_deg_abs_eq_lem derivDef_48
  have hB' : AbelianHeightsSpanNs2 z (s * 1) (C (derivative B)) := by rw [← deriv_coeff_lt_lem_14]; exact hB.polynomialRingsDef_130 h_le_hyp_2858
  have hR' : AbelianHeightsSpanNs2 z (s * 1) (C (derivative R)) := by rw [← deriv_coeff_lt_lem_14]; exact hR.polynomialRingsDef_130 derivDef_48
  have convexMeasureDef_96 : DegreeLe (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact coeff_nat_deg_eq_lem_16 (combinatorics_graph_prop_lem_150 (log_height_sum_le_lem_18 _) (combinatorics_graph_prop_lem_150 h_step_hyp_32074 derivDef_48))
      (combinatorics_graph_prop_lem_150 (log_height_sum_le_lem_18 _) (combinatorics_graph_prop_lem_150 h_le_hyp_2858 h_step_hyp_62526))
  refine ⟨?_, ?_⟩
  · unfold derivAbsDef_8
    refine nat_deg_le_lem_104 (coeff_nat_deg_eq_lem_16 (combinatorics_graph_prop_lem_150 (deriv_nat_deg_abs_eq_lem dA) (combinatorics_graph_prop_lem_150 h_le_hyp_2858 derivDef_48))
      (combinatorics_graph_prop_lem_150 (deriv_coeff_eq_lem_10 dA) (combinatorics_graph_prop_lem_150 IsConvexMeasureEqPred148 h_le_hyp_2858))) (artin_galois_prop_lem_2202 (combinatorics_graph_prop_lem_150 dA convexMeasureDef_96) (by omega))
  · have t1 := (hA.polynomialRingsDef_130 dA).mul (hB.mul hR h_le_hyp_2858 derivDef_48) (deriv_nat_deg_abs_eq_lem dA) (combinatorics_graph_prop_lem_150 h_le_hyp_2858 derivDef_48)
    have t2 := (hA.mvpoly_poly_deriv_mem_lem dA).mul (hE.mul hB IsConvexMeasureEqPred148 h_le_hyp_2858) (deriv_coeff_eq_lem_10 dA) (combinatorics_graph_prop_lem_150 IsConvexMeasureEqPred148 h_le_hyp_2858)
    have hM : AbelianHeightsSpanNs2 (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR h_step_hyp_32074 derivDef_48).polynomial_rings_eq_zero_lem_4 (m + 1)).add ((hB.mul hR' h_le_hyp_2858 h_step_hyp_62526).polynomial_rings_eq_zero_lem_4 m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have matrix_linear_le_lem_2088 := hA.mul hM dA convexMeasureDef_96
    unfold derivAbsDef_8
    refine ((t1.add t2).core_arithmetic_prop_lem_12 matrix_linear_le_lem_2088).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def absDef_312 (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * absDef_312 g s m

omit [NumberField F] in
theorem abelian_heights_eq_lem_2430 {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : AbelianHeightsSpanNs2 z 1 (C B)) (hR : AbelianHeightsSpanNs2 z 1 (C R)) (h_le_hyp_2858 : DegreeLe (C B) s) (derivDef_48 : DegreeLe (C R) s)
    (hQ : AbelianHeightsSpanNs2 x N (C (B ^ (m + 1) * R ^ m))) (logSumDef_26 : DegreeLe (C (B ^ (m + 1) * R ^ m)) d) :
    DegreeLe (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    AbelianHeightsSpanNs2 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨combinatorics_graph_prop_lem_150 logSumDef_26 (combinatorics_graph_prop_lem_150 h_le_hyp_2858 derivDef_48), (hQ.mul (hB.mul hR h_le_hyp_2858 derivDef_48) logSumDef_26 (combinatorics_graph_prop_lem_150 h_le_hyp_2858 derivDef_48)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have val_fld_5668 : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right val_fld_5668 (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem polynomial_rings_mem_of_matrix_lem {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : AbelianHeightsSpanNs2 z 1 (C B)) (hR : AbelianHeightsSpanNs2 z 1 (C R)) (hE : AbelianHeightsSpanNs2 z 1 E)
    (h_le_hyp_2858 : DegreeLe (C B) s) (derivDef_48 : DegreeLe (C R) s) (IsConvexMeasureEqPred148 : DegreeLe E s) (hA : AbelianHeightsSpanNs2 x₀ 1 A) (dA : DegreeLe A g)
    (hB₀ : AbelianHeightsSpanNs2 x₀ 1 (C B)) (h_step_hyp_60840 : DegreeLe (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      DegreeLe (derivAbsDef_12 B R E A m) (g + m * (s + s)) ∧ AbelianHeightsSpanNs2 x (absDef_312 g s m) (derivAbsDef_12 B R E A m) ∧
      DegreeLe (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      AbelianHeightsSpanNs2 x (absDef_312 g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [derivAbsDef_12] using dA,
      by simpa [derivAbsDef_12, absDef_312] using hA, by simpa using h_step_hyp_60840, by simpa [absDef_312] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_step_hyp_22530, h_measurable_hyp_14, logSumDef_26, hQ⟩ := ih
    obtain ⟨matrix_le_lem_204, h_step_hyp_56120⟩ := hz
    have st := witt_subspace_prop_of_witt_poly_lem_4 (m := m) hB hR hE h_le_hyp_2858 derivDef_48 IsConvexMeasureEqPred148 h_measurable_hyp_14 h_step_hyp_22530
    have sq := abelian_heights_eq_lem_2430 hB hR h_le_hyp_2858 derivDef_48 hQ logSumDef_26
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (matrix_le_lem_204, matrix_le_lem_204)), by simp [hk, h_step_hyp_56120]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have h_step_hyp_21172 : z ≠ 0 := fun h => by simp [h] at h_step_hyp_56120
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (matrix_le_lem_204, matrix_le_lem_204); simp [h_step_hyp_56120] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq h_step_hyp_21172 h_step_hyp_21172, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [derivAbsDef_12, absDef_312, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [absDef_312, mul_assoc] using sq.2
end Iterate
theorem abs_le_lem_812 (g s : ℕ) (m : ℕ) : absDef_312 g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [absDef_312]
  | succ m ih =>
    simp only [absDef_312]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * absDef_312 g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem abs_le_lem_1382 (g s : ℕ) : ∀ m, 1 ≤ absDef_312 g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [absDef_312]; have := abs_le_lem_1382 g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end AbelianHeightsSpanNs

open AbelianHeightsSpanNs

def IsAbsLePred168 (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma artin_galois_eq_zero_lem_174 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma coeff_le_lem_90 {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [artin_galois_eq_zero_lem_174] using h0

private lemma convex_measure_le_lem_1108 (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ IsAbsLePred168 g c * (m + 1) := by
  unfold IsAbsLePred168
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma combinatorics_graph_le_lem_1326 {MatrixLinearNs1250 H L m c1 c2 matrix_linear_eq_lem_12938 : ℝ} (hS1 : 1 ≤ MatrixLinearNs1250) (hH : 0 ≤ H) (h_le_hyp_4022 : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * MatrixLinearNs1250 ^ 2 + m * (16 * MatrixLinearNs1250 ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * MatrixLinearNs1250))
    (h3 : matrix_linear_eq_lem_12938 ≤ 2 * MatrixLinearNs1250 ^ 2 * H + m * (6 * MatrixLinearNs1250 ^ 3 * (1 + H))) :
    c1 + c2 + matrix_linear_eq_lem_12938 ≤ 100 * MatrixLinearNs1250 ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : MatrixLinearNs1250 ^ 2 ≤ MatrixLinearNs1250 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1250 ^ 3 ≤ MatrixLinearNs1250 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have matrix_linear_le_lem_512 : MatrixLinearNs1250 ^ 4 ≤ MatrixLinearNs1250 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : MatrixLinearNs1250 ≤ MatrixLinearNs1250 ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ MatrixLinearNs1250 ^ 5 := one_le_pow₀ hS1
  have witt_subspace_eq_lem_336 : m * MatrixLinearNs1250 ^ 4 ≤ m * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left matrix_linear_le_lem_512 hm0
  have core_arithmetic_exists_lem_182 : m * MatrixLinearNs1250 ≤ m * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have matrix_linear_ne_zero_lem_334 : m * MatrixLinearNs1250 ^ 3 ≤ m * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left core_arithmetic_ne_zero_lem_70 hm0
  have core_arithmetic_exists_lem_1208 : m * 1 ≤ m * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have polynomial_rings_eq_lem_2634 : (m * L) * 1 ≤ (m * L) * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 h_le_hyp_4022)
  have core_arithmetic_eq_lem_8902 : MatrixLinearNs1250 ^ 2 * H ≤ MatrixLinearNs1250 ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have h_le_hyp_9824 : (m * H) * MatrixLinearNs1250 ^ 3 ≤ (m * H) * MatrixLinearNs1250 ^ 5 := mul_le_mul_of_nonneg_left core_arithmetic_ne_zero_lem_70 (mul_nonneg hm0 hH)
  have r1 : 0 ≤ MatrixLinearNs1250 ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * MatrixLinearNs1250 ^ 5 := by positivity
  have matrix_linear_le_lem_238 : 0 ≤ MatrixLinearNs1250 ^ 5 * H := by positivity
  have matrix_linear_le_lem_1950 : 0 ≤ m * MatrixLinearNs1250 ^ 5 := by positivity
  have val_fld_864 : 0 ≤ m * L * MatrixLinearNs1250 ^ 5 := by positivity
  have prop_fld_2136 : 0 ≤ MatrixLinearNs1250 ^ 5 := by positivity
  linarith

theorem log_prop_lem_38 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : CoreArithmeticNs42 F t y g H f)
    (hy : CoreArithmeticNs42 F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    CoreArithmeticNs42 F t y (IsAbsLePred168 g c * (m + 1)) (IsAbsLePred168 g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, h_le_hyp_2858, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, hfe⟩ := hf
  obtain ⟨E, R, h_step_hyp_14068, IsConvexMeasureEqPred148, derivDef_48, h_ideal_hyp_78, hRh, h_step_hyp_28484⟩ := hy
  set s := g + c with hs
  have h_step_hyp_62410 : DegreeLe (C B) g := coeff_lt_of_nat_deg_lem h_le_hyp_2858
  have h_step_hyp_22580 : ∀ k, DegreeLe (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have h_diff_hyp_86 : ∀ k, DegreeLe (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact artin_galois_prop_lem_2202 IsConvexMeasureEqPred148 (by omega)
    · exact artin_galois_prop_lem_2202 h_step_hyp_62410 (by omega)
    · exact artin_galois_prop_lem_2202 (coeff_lt_of_nat_deg_lem derivDef_48) (by omega)
  have hA := abelian_heights_prop_lem_312 ![A, C B] h_step_hyp_22580 0
  have hB₀ := abelian_heights_prop_lem_312 ![A, C B] h_step_hyp_22580 1
  have hE := abelian_heights_prop_lem_312 ![E, C B, C R] h_diff_hyp_86 0
  have hB := abelian_heights_prop_lem_312 ![E, C B, C R] h_diff_hyp_86 1
  have hR := abelian_heights_prop_lem_312 ![E, C B, C R] h_diff_hyp_86 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_step_hyp_22530, h_measurable_hyp_14, logSumDef_26, hQ⟩ := polynomial_rings_mem_of_matrix_lem hB hR hE (h_diff_hyp_86 1) (h_diff_hyp_86 2) (h_diff_hyp_86 0) hA dA
    hB₀ h_step_hyp_62410 ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set MatrixLinearNs1250 : ℝ := (s : ℝ) + 1 with h_step_hyp_39036
  have hS1 : 1 ≤ MatrixLinearNs1250 := by simp [h_step_hyp_39036]
  set L := Real.log ((m : ℝ) + 1) with h_log_abs_hyp_20
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ MatrixLinearNs1250 := by simp [h_step_hyp_39036, hs]
  have hc : (c : ℝ) + 1 ≤ MatrixLinearNs1250 := by simp [h_step_hyp_39036, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * MatrixLinearNs1250 ^ 2 + m * (16 * MatrixLinearNs1250 ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have matrix_linear_eq_lem_9940 : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * MatrixLinearNs1250 ^ 2 := by nlinarith
    have matrix_linear_eq_lem_662 : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * MatrixLinearNs1250 ^ 4 := by
      rw [← h_step_hyp_39036]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have norm_le_lem_26 : Real.log (absDef_312 g s m) ≤ m * (3 + 6 * L + 15 * MatrixLinearNs1250) := by
    have hb := abs_le_lem_812 g s m
    have hb1 := abs_le_lem_1382 g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (absDef_312 g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * MatrixLinearNs1250) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have matrix_linear_eq_lem_9940 : (g : ℝ) + 2 * s + 1 ≤ 3 * MatrixLinearNs1250 := by simp [h_step_hyp_39036, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * MatrixLinearNs1250 := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have h_step_hyp_17138 : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have h_le_hyp_11060 : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have h_lt_hyp_1960 : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (h_ideal_hyp_78 i j).trans h_le_hyp_11060
    · exact coeff_le_lem_90 B h0 (fun j => (h_mvpoly_poly_ne_zero_hyp j).trans h_lt_hyp_1960) i j
    · exact coeff_le_lem_90 R h0 (fun j => (hRh j).trans h_le_hyp_11060) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact h_step_hyp_20170 i j
    · exact coeff_le_lem_90 B hH h_mvpoly_poly_ne_zero_hyp i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * MatrixLinearNs1250 ^ 2 * H + m * (6 * MatrixLinearNs1250 ^ 3 * (1 + H)) := by
    have a1 := log_height_finrank_le_of_coeff_abs_lem ![A, C B] g hx0
    have a2 := log_height_finrank_le_of_coeff_abs_lem ![E, C B, C R] s h_step_hyp_17138
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have mvpoly_poly_eq_lem_1986 : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * MatrixLinearNs1250 ^ 2 * H := by gcongr
    have polynomial_rings_eq_lem_4406 : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * MatrixLinearNs1250 ^ 3 * (1 + H) := by
      rw [← h_step_hyp_39036]
      have : MatrixLinearNs1250 ^ 2 * ((c + 1) * (1 + H)) ≤ MatrixLinearNs1250 ^ 2 * (MatrixLinearNs1250 * (1 + H)) := by gcongr
      nlinarith
    have polynomial_rings_eq_lem_3516 : 2 * (Height.logHeight (coeffAbsDef_6 ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * MatrixLinearNs1250 ^ 3 * (1 + H) := by linarith
    have polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 hm0
    linarith
  have hbound : ∀ u, AbelianHeightsSpanNs4 x (absDef_312 g s m) u →
      ht u ≤ (IsAbsLePred168 g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (log_height_finrank_log_le_lem_2 (abs_le_lem_1382 g s m) hk hu).trans ?_
    have hP : (IsAbsLePred168 g c : ℝ) = 100 * MatrixLinearNs1250 ^ 5 := by simp [IsAbsLePred168, h_step_hyp_39036, hs]
    rw [hP]
    exact combinatorics_graph_le_lem_1326 hS1 hH h_le_hyp_4022 hm0 hc1 norm_le_lem_26 hc3
  refine ⟨derivAbsDef_12 B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_step_hyp_14068), ?_, ?_,
    fun i j => ?_, fun j => ?_, abelian_heights_eq_lem_1760 hD h_step_hyp_28484 hfe m⟩
  · exact artin_galois_prop_lem_2202 h_step_hyp_22530 (convex_measure_le_lem_1108 g c m)
  · have := logSumDef_26.2 0
    rw [coeff_C_zero] at this
    exact this.trans (convex_measure_le_lem_1108 g c m)
  · exact hbound _ (h_measurable_hyp_14 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end Corollaries.Curves
