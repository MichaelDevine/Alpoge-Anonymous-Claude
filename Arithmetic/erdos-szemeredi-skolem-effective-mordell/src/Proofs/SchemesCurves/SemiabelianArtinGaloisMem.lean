import Proofs.SchemesCurves.SemiabelianMvpolyPolyFinrank

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace SchemesCurvesNs290

theorem artin_galois_mem_of_val_lem {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem prod_eq_lem_104 {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    InLogLattice O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end SchemesCurvesNs290

theorem schemes_curves_exists_lem_202 : IsSchemesCurvesEqPred20 := by
  intro C h_step_hyp_53414 h_mem_hyp_1476 h_step_hyp_5940 h_step_hyp_32798 formHeight hLog h_eq_hyp_5778 h_eq_hyp_5122 hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have prop_fld_1970 : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, h_step_hyp_16728⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := h_step_hyp_16728 ▸ div_pos hδ hg'
  have h_lt_hyp_1080 : (g : ℝ) * ε = δ := by rw [h_step_hyp_16728]; field_simp
  obtain ⟨IsMatrixLinearExistsPred476, h_mem_hyp_3354, h_step_hyp_31492⟩ := h_step_hyp_32798 ε hε
  obtain ⟨d, h_step_hyp_16406⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [h_step_hyp_16406]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, h_step_hyp_8568⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [h_step_hyp_8568, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, h_step_hyp_21066⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * IsMatrixLinearExistsPred476) :=
    ⟨_, rfl⟩
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have schemes_curves_mem_lem_272 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by rintro rfl; norm_num at schemes_curves_mem_lem_272
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have h_zmod_hyp_30 : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [h_step_hyp_60652]; linarith
  set t : ℕ := 2 ^ k with h_step_hyp_45322
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, h_step_hyp_58940⟩ := hPow K t g ht
  obtain ⟨S, hS, h_log_sum_mem_hyp_26⟩ := h_eq_hyp_5122 K (2 * (16 * t - 1)) (by omega)
  have h_step_hyp_39100 : ∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w := fun w hw =>
    h_step_hyp_58940 w fun hm => hS w hw (SchemesCurvesNs290.artin_galois_mem_of_val_lem w.asIdeal w.isPrime core_arithmetic_exists_lem_758 hm)
  obtain ⟨-, m0, -, -⟩ := h_mem_hyp_1476 K A
  obtain ⟨m, h_step_hyp_62116, matrix_eq_lem_588, h_step_hyp_48614⟩ := formHeight K A.SchemesCurvesStruct8 A.dim t x y
    (fun j => (m0.coord j : A.SchemesCurvesStruct8)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, h_step_hyp_56340⟩ : ∃ V : ℝ, V = (2 * (IsMatrixLinearExistsPred476 * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have h_norm_le_hyp_128 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (IsMatrixLinearExistsPred476 * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos h_mem_hyp_3354 (Real.rpow_pos_of_pos h_norm_le_hyp_128 _))
  have hV : 0 < V := h_step_hyp_56340 ▸ pow_pos hbase _
  have h_step_hyp_53082 : (2 * ENNReal.ofReal (IsMatrixLinearExistsPred476 * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [h_step_hyp_56340, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have h_mem_hyp_368 : ∀ s, m.IsCoeffNormSumEqPred s ≤ ENNReal.ofReal V := by
    intro s
    rw [← h_step_hyp_53082]
    refine (h_step_hyp_48614 s).2.trans ?_
    gcongr
    exact h_step_hyp_31492 t ht
  have hreg : m.Regular2 := fun s =>
    ⟨(h_step_hyp_48614 s).1, lt_of_le_of_lt (h_mem_hyp_368 s) ENNReal.ofReal_lt_top⟩
  have diff_on_diff_exists_lem_8 : ∀ O : ValuationSubring A.SchemesCurvesStruct8,
      InLogLattice O 1 (m.primeSpectrumCoeffDef K A.SchemesCurvesStruct8) := by
    intro O
    simp only [AbelianHeightsNs168.primeSpectrumCoeffDef, Algebra.algebraMap_self_apply, h_step_hyp_62116, matrix_eq_lem_588]
    exact SchemesCurvesNs290.prod_eq_lem_104 O _ _ fun i =>
      hLog K A.SchemesCurvesStruct8 O t (x i) (y i) (hgen.1 i)
  have hab := h_eq_hyp_5778 K A.SchemesCurvesStruct8 A.dim m V hV h_mem_hyp_368 diff_on_diff_exists_lem_8
  obtain ⟨h, hh, h_step_hyp_270⟩ := h_step_hyp_5940 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [h_step_hyp_16406]; exact_mod_cast hab
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have coeff_ne_zero_of_val_lem : (polynomial_rings_prop_of_finrank_lem m).Nonempty := ⟨_, h_step_hyp_53414 0 K A S h_step_hyp_39100 m hreg⟩
  have hst : h ≤ artinGaloisDef_884 m := le_csInf coeff_ne_zero_of_val_lem fun H hH => h_step_hyp_270 H hH
  refine ⟨A, S, m, hdim, h_step_hyp_39100, hreg, ?_⟩
  rw [← h_step_hyp_16406, ← h_step_hyp_8568]
  rw [← h_step_hyp_16406] at h_log_sum_mem_hyp_26
  set MatrixLinearNs1282 := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with h_mem_hyp_4102
  have h_le_hyp_14468 : 0 ≤ MatrixLinearNs1282 := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_log_hyp_278 : Real.log t = T := by
    rw [h_step_hyp_60652, h_step_hyp_45322, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) h_norm_le_hyp_128.ne', h_log_hyp_278]
  have h_log_hyp_274 : Real.log V = g * (Real.log (2 * IsMatrixLinearExistsPred476) + (ε - 1) * T) := by
    rw [h_step_hyp_56340, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos h_mem_hyp_3354
      (Real.rpow_pos_of_pos h_norm_le_hyp_128 _))), Real.log_mul h_mem_hyp_3354.ne' (Real.rpow_pos_of_pos h_norm_le_hyp_128 _).ne',
      Real.log_rpow h_norm_le_hyp_128, h_log_hyp_278, Real.log_mul two_ne_zero h_mem_hyp_3354.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * IsMatrixLinearExistsPred476) := by
    rw [h_log_hyp_274]
    linear_combination (-T) * h_step_hyp_59250 + (-T / 2) * h_lt_hyp_1080
  have h_step_hyp_61424 : 0 ≤ (MatrixLinearNs1282 + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : MatrixLinearNs1282 / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (MatrixLinearNs1282 + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((MatrixLinearNs1282 + D) / d) ≤ a' * ((MatrixLinearNs1282 + D) / d) := mul_le_mul_of_nonneg_right prop_fld_1970 h_step_hyp_61424
  have h2 : a' * ((MatrixLinearNs1282 + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * IsMatrixLinearExistsPred476) := by
    rw [h_step_hyp_21066]; ring
  linarith

end Arithmetic2.AbelianHeights.Semiabelian
