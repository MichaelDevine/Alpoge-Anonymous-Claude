import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

namespace WittSubspaceNs906

variable {F : Type} [Field F] [NumberField F]

theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

theorem polynomial_rings_le_lem_726 (d q r : ℕ) : 3 * d + 2 * q + 2 ≤ wittSubspaceDef_410 d q r := by
  unfold wittSubspaceDef_410
  have h1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : d + q + 2 ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by nlinarith
  have h4 : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 = 100 * ((q + 1) ^ 3 * (d + q + 2) ^ 2) := by ring
  omega

theorem log_le_lem_408 (d q r : ℕ) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    (d : ℝ) * L + Real.log (2 * ((d : ℝ) + q + 1)) < wittSubspaceDef_410 d q r * (L + B) ∧
      L ≤ wittSubspaceDef_410 d q r * (L + B) := by
  have hn : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hc : (3 * d + 2 * q + 2 : ℝ) ≤ wittSubspaceDef_410 d q r := by exact_mod_cast polynomial_rings_le_lem_726 d q r
  have prop_fld_2202 : (3 * d + 2 * q + 2 : ℝ) * L ≤ wittSubspaceDef_410 d q r * L :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h_eq_hyp_5226 : (wittSubspaceDef_410 d q r : ℝ) * L ≤ wittSubspaceDef_410 d q r * (L + B) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hL' : 0 ≤ ((d : ℝ) + q + 1) * (L - 1) := mul_nonneg (by positivity) (by linarith)
  constructor <;> nlinarith

theorem inf_place_log_prop_of_finrank_sum_lem (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm x = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have e : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  unfold logNorm
  rw [e, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx').ne')]
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]

theorem log_abs_le_lem_128 (x : 𝓞 F) : logNorm x ≤ Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) := by
  unfold logNorm Arithmetic2.artinGaloisDef
  rcases eq_or_ne (Algebra.norm ℤ x) 0 with h | h
  · simp [h]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem mvpoly_poly_log_ne_zero_lem (x : 𝓞 F) (k : ℕ) : logNorm (x ^ k) = k * logNorm x := by
  unfold logNorm
  rw [map_pow, Int.cast_pow, abs_pow, Real.log_pow]

variable {q r : ℕ} {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : WittSubspaceNs1016 F r}

theorem witt_subspace_ne_zero_lem_58 (hR : R.CoreArithmeticNs3170 q G a b B) : R.wittSubspaceDef_534 ≠ 0 := by
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro hp
    have hs := hR.split
    rw [hp, zero_mul] at hs
    exact mul_ne_zero (by exact_mod_cast hR.val_fld_1806.2.1) hR.schemes_curves_iff_lem_148 hs
  intro h0
  unfold WittSubspaceNs1016.wittSubspaceDef_534 at h0
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
  have hex : ex r j - 1 ≠ 0 := by
    intro he
    rw [he, pow_zero] at hj
    exact one_ne_zero hj
  have core_arithmetic_le_lem_6836 : R.part j = 0 := pow_eq_zero_iff hex |>.mp hj
  exact mvpoly_poly_tot_deg_le_lem_206 (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [core_arithmetic_le_lem_6836, zero_pow (by omega)]))

theorem finrank_log_le_lem (hR : R.CoreArithmeticNs3170 q G a b B) (hnum : R.num ≠ 0) :
    finrank ℚ F * (AbcStatement.ht ((a : F) / b) - finrank ℚ F * discrLogAbsDef_6 F - Real.log (2 * (finrank ℚ F + q + 1))) ≤
      logNorm R.num := by
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hs := Finset.sum_le_sum fun (w : InfinitePlace F) (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hR.inf_place_finrank_fld w) (Nat.cast_nonneg (α := ℝ) w.mult)
  rw [← Finset.sum_mul, h_step_hyp_6248] at hs
  rw [inf_place_log_prop_of_finrank_sum_lem _ hnum]
  exact hs

end WittSubspaceNs906

open WittSubspaceNs906 in
theorem finrank_lt_lem_118 : WittSubspaceNs906 := by
  intro hc F _ _ q r K' G B a b R _ _ hB hR hh
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlt, h_lt_hyp_576⟩ := log_le_lem_408 (finrank ℚ F) q r (discrLogAbsDef_6 F) B (discr_abs_le_lem_18 F) hB
  have hnum : R.num ≠ 0 := by
    intro h0
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hw := hR.inf_place_finrank_fld w
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  have h_eq_hyp_1620 := witt_subspace_ne_zero_lem_58 hR
  have hX := finrank_log_le_lem hR hnum
  have mvpoly_poly_tot_deg_le_lem_206 : logNorm (R.num ^ K' * R.wittSubspaceDef_534) = K' * logNorm R.num + logNorm R.wittSubspaceDef_534 := by
    rw [(hc F _ _).2.2.2.2.2.2.1 (pow_ne_zero _ hnum) h_eq_hyp_1620, mvpoly_poly_log_ne_zero_lem]
  have combinatorics_graph_ne_zero_lem_98 := log_abs_le_lem_128 (R.num ^ K' * R.wittSubspaceDef_534)
  have hg := hR.ideal_le_fld
  have h_integral_hyp_2 := hR.radical
  have hgcd := hR.ideal_norm_ideal_le_fld
  set o : ℝ := (wittSubspaceDef_410 (finrank ℚ F) q r : ℝ) * (discrLogAbsDef_6 F + B)
  set h := AbcStatement.ht ((a : F) / b)
  have h_le_hyp_14208 : (finrank ℚ F : ℝ) * (h - o) ≤ logNorm R.num := by nlinarith
  have h_step_hyp_880 : (K' : ℝ) * ((finrank ℚ F : ℝ) * (h - o)) ≤ K' * logNorm R.num :=
    mul_le_mul_of_nonneg_left h_le_hyp_14208 (Nat.cast_nonneg _)
  have h_le_hyp_3500 : (finrank ℚ F : ℝ) * discrLogAbsDef_6 F ≤ finrank ℚ F * o := mul_le_mul_of_nonneg_left h_lt_hyp_576 hd.le
  have e : (finrank ℚ F : ℝ) * ((1 - 2 / (r : ℝ)) * (logNorm (R.value_2 G) / finrank ℚ F)) =
      (1 - 2 / (r : ℝ)) * logNorm (R.value_2 G) := by
    field_simp
  nlinarith

end Arithmetic2.WittSubspaceNs82
