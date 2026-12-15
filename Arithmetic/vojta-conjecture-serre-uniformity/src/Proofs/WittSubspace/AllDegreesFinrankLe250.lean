import Proofs.MatrixLinear.AllDegreesMatrixLinearEq
import Proofs.AbelianHeights.AllDegreesCoreArithmeticExists
import Proofs.CoreArithmetic.IntegralPointsCoreArithmeticLePart2
import Proofs.PolynomialRings.IntegralPointsPolyTotDeg
import Proofs.CoreArithmetic.IntegralPointsMvpolyPolySupp
import Proofs.ArtinGalois.IntegralPointsLogLe156
import Proofs.WittSubspace.AllDegreesFormMono

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Polynomial PlacedTensorLiouville IsDedekindDomain
open D (linearRecurrenceDef_156)
open WittSubspaceNs70 (logHeightFinrankDef_2)
open AllDegreesForm (finrankLogDef_14 logNorm IsWittSubspaceNeZeroPred20 finrank_le_lem_206 finrank_le_lem_330 witt_subspace_prop_of_witt_mvpoly_lem_60 log_le_lem_1510)

theorem finrank_le_lem_250 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : 30 * a * N ^ 2 * 1 ≤ polynomialRingsDef_192 a N := by
  unfold polynomialRingsDef_192
  rw [mul_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow two_ne_zero a))
    (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem witt_subspace_le_of_finrank_lem {F : Type} [Field F] [NumberField F] (t : F) {j : ℕ} (hj : j ≤ Module.finrank ℚ F) :
    AbcStatement.ht t ≤ AbcStatement.ht (t + j) + finrankLogDef_14 F := by
  have h₁ := ArtinGaloisNs1238.log_le_lem_156 (t + j) (-(j : F))
  have h₂ : AbcStatement.ht (-(j : F)) = AbcStatement.ht (j : F) := by unfold AbcStatement.ht; rw [Height.logHeight₁_neg]
  have h₃ : Real.log j ≤ Real.log (Module.finrank ℚ F) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hj)
  rw [add_neg_cancel_right, h₂] at h₁
  unfold finrankLogDef_14
  linarith [ArtinGaloisNs1238.log_le_lem_392 (F := F) j, log_le_lem_1510 F]

theorem witt_subspace_prop_lem_206 (hE : IsWittMvpolyPolyLtPred18) {a N l Q : ℕ} {F : Type} [Field F] [NumberField F] {T : ℝ}
    (hC : ∀ J, T ≤ J → IsWittSubspaceNeZeroPred20 F (Fin 5) (Fin 2) 2 1 (polynomialRingsDef_192 a N) Q J)
    (ha : 1 ≤ a) (hN : 2 ≤ N) {ArtinGaloisNs1534 : (𝓞 F)[X][X]} {x y w u1 core_arithmetic_eq_lem_20322 m0 M : 𝓞 F}
    {B Λ h μ : ℝ} (hB : 100 ≤ B) (h_le_hyp_7142 : 1 ≤ Λ) (n₃ : 8 * B ^ 2 * Λ ≤ h) (n₄ : Q * (2 * Λ) ≤ h) (h_step_hyp_25520 : T ≤ h)
    (h_step_hyp_30772 : (matrixDef_200 a N : ℝ) + 1 ≤ B ^ 2) (h_sum_hyp_130 : B ≤ (polynomialRingsDef_192 a N : ℝ)) (h_step_hyp_33440 : 20 * μ ≤ B) (h_step_hyp_23764 : (a : ℝ) ≤ μ)
    (matrixLinearDef_1608 : logHeightFinrankDef_2 x ≤ h + Λ) (IsMatrixSumEqPred2 : logHeightFinrankDef_2 y ≤ a * (h + 3 * Λ))
    (matrix_linear_eq_lem_2540 : 2 * N * logHeightFinrankDef_2 w ≤ h + Λ) (matrix_linear_eq_lem_6136 : logHeightFinrankDef_2 u1 ≤ h + Λ) (artin_galois_eq_lem_9990 : logHeightFinrankDef_2 core_arithmetic_eq_lem_20322 ≤ h + Λ)
    (h_le_hyp_734 : h - 1 ≤ logNorm x)
    (hρ : ∀ q, (rho a N ArtinGaloisNs1534 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧ (∀ m, logHeightFinrankDef_2 ((rho a N ArtinGaloisNs1534 m0 q).coeff m) ≤ 2 * Λ) ∧
      MvPolynomial.eval ![x, y, w, u1, core_arithmetic_eq_lem_20322] (rho a N ArtinGaloisNs1534 m0 q) = 0)
    (hx0 : x ≠ 0) (prop_fld_1538 : M ≠ 0) (sM : logHeightFinrankDef_2 M ≤ h + B * (h + Λ))
    (hp : ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), IsUnit (σ M) → N < p →
      CoreArithmeticNs3170 a N l p (ArtinGaloisNs1534.map (mapRingHom σ)) (σ m0) fun i => σ (![x, y, w, u1, core_arithmetic_eq_lem_20322] i)) : False := by
  obtain ⟨k₁, -, -, -, -, h_step_hyp_1334, h_step_hyp_29718, -⟩ := core_arithmetic_le_lem_1454 ha hN le_rfl
  have k₄ := finrank_le_lem_250 ha hN
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_val_hyp_276 : 8 * Λ ≤ h := by
    have : Λ ≤ B ^ 2 * Λ := le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))
    linarith
  have h0 : 0 < h := by linarith
  have hμ1 : 1 ≤ μ := by linarith
  have h_step_hyp_31348 : h ≤ μ * h := le_mul_of_one_le_left h0.le hμ1
  have matrix_eq_zero_lem_168 : 0 < 10 * μ * h := by positivity
  have h_le_hyp_5754 : h ≤ 10 * μ * h := by linarith
  have h_finrank_eq_hyp_24 := core_arithmetic_le_lem_5224 h_le_hyp_7142 n₃ (Nat.cast_nonneg (matrixDef_200 a N)) h_step_hyp_30772 le_rfl hμ1 (h_step_hyp_33440.trans h_sum_hyp_130)
    ((one_mul _).trans_le h_le_hyp_734)
  rw [one_mul] at h_finrank_eq_hyp_24
  set τ := (h + 3 * Λ) / (10 * μ * h) with hτ
  have h_le_hyp_8702 : 0 ≤ τ := by positivity
  have h_step_hyp_53892 : τ * (10 * μ * h) = h + 3 * Λ := div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne'
  have h_le_hyp_6656 : τ * μ ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ h0
    have : τ * μ * h = (h + 3 * Λ) / 10 := by rw [← h_step_hyp_53892]; ring
    linarith
  have hsize : ∀ (c v : ℝ), c ≤ μ → v ≤ c * (h + 3 * Λ) → v ≤ τ * c * (10 * μ * h) ∧ τ * c ≤ 1 / 4 :=
    fun c v hc hvc => ⟨by rw [mul_right_comm, h_step_hyp_53892, mul_comm]; exact hvc,
      (mul_le_mul_of_nonneg_left hc h_le_hyp_8702).trans h_le_hyp_6656⟩
  have hMk : logHeightFinrankDef_2 M ≤ (polynomialRingsDef_192 a N : ℝ) * (10 * μ * h) := by
    have b₁ : B * (h + Λ) ≤ B * (2 * h) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b₂ : h ≤ B * h := le_mul_of_one_le_left h0.le (by linarith)
    have b₃ : B * (10 * h) ≤ (polynomialRingsDef_192 a N : ℝ) * (10 * μ * h) :=
      mul_le_mul h_sum_hyp_130 (by linarith) (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨p, hpp, σ, h_not_hyp_164, hkp, h_mem_hyp_1406⟩ := hC (10 * μ * h) (h_step_hyp_25520.trans h_le_hyp_5754) ![x, y, w, u1, core_arithmetic_eq_lem_20322] (rho a N ArtinGaloisNs1534 m0) (fun _ => 0)
    (fun _ => matrixDef_200 a N + 1) (fun i => τ * wt a N i) (fun _ => matrixDef_200 a N * τ) M
    (fun i => by
      fin_cases i
      · exact hsize 1 (logHeightFinrankDef_2 x) hμ1 (by linarith)
      · exact hsize a (logHeightFinrankDef_2 y) h_step_hyp_23764 IsMatrixSumEqPred2
      · refine hsize (1 / (2 * N)) (logHeightFinrankDef_2 w) (le_trans (by rw [div_le_one (by linarith)]; linarith) hμ1) ?_
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]
        linarith
      · exact hsize 1 (logHeightFinrankDef_2 u1) hμ1 (by linarith)
      · exact hsize 1 (logHeightFinrankDef_2 core_arithmetic_eq_lem_20322) hμ1 (by linarith))
    (fun q => ⟨⟨(hρ q).1.trans (h_step_hyp_1334.trans k₄), fun m => le_trans (mul_le_mul_of_nonneg_left
      ((hρ q).2.1 m) hQ) (n₄.trans h_le_hyp_5754)⟩, (hρ q).2.2⟩)
    (fun _ _ => ⟨k₁, hx0, by positivity,
      by rw [Nat.cast_add_one]; exact h_finrank_eq_hyp_24⟩) prop_fld_1538 ((finrank_le_lem_330 M).trans hMk)
  obtain ⟨P, h₁, h₂, h₃, coeff_ne_zero_of_val_lem⟩ := hE a N l p hkp _ _ _ (hp p σ h_not_hyp_164 (lt_of_le_of_lt (h_step_hyp_29718.trans k₄) hkp))
  simp only [mvpoly_poly_eq_lem_232 a N _ _ σ ArtinGaloisNs1534 m0] at h₃
  exact coeff_ne_zero_of_val_lem (h_mem_hyp_1406 P (witt_subspace_prop_of_witt_mvpoly_lem_60 h₁ (mul_comm τ (matrixDef_200 a N : ℝ) ▸ D.witt_subspace_mem_lem_522 h_le_hyp_8702 h₂) h₃))

theorem log_exists_lem_2 (hM : ArtinGaloisNs80) (hE : IsWittMvpolyPolyLtPred18) : ZetaLSeriesNs := by
  intro a N l Q F _ _ G S s t T hJ₀ hC hD hirr hst core_arithmetic_eq_lem_15176
  obtain ⟨Y, hY⟩ : ∃ Y, Y = polynomialRingsDef_30 G + Real.log (l + 1) + finrankLogDef_14 F + idealNormIdealFinrankDef S := ⟨_, rfl⟩
  rw [← hY]
  by_contra hlt
  rw [not_le] at hlt
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨-, hB0, val_fld_3706, h_le_hyp_1628, h_step_hyp_16512, hBN, h_step_hyp_30772, -, h_step_hyp_33440⟩ := core_arithmetic_le_lem_346 ha hN le_rfl
  have h_sum_hyp_130 : ArtinGaloisStruct12 a N 1 ≤ (polynomialRingsDef_192 a N : ℝ) := by unfold ArtinGaloisStruct12; exact_mod_cast finrank_le_lem_250 ha hN
  simp only [Nat.cast_one, mul_one] at val_fld_3706 h_step_hyp_16512
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h_step_hyp_23764 : (a : ℝ) ≤ ((max a 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left a 1
  have y₁ : 0 ≤ polynomialRingsDef_30 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have y₂ : 0 ≤ Real.log ((l : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have y₃ := finrank_le_lem_206 (F := F)
  have y₄ : 0 ≤ idealNormIdealFinrankDef S :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨ArtinGaloisNs1534, j, s', h_coeff_eq_hyp_48, h_le_hyp_12454, h_step_hyp_49870, supp_coeff_le_of_mvpoly_poly_lem_80, matrix_linear_exists_lem_288, hj, hφ⟩ := hM a N l F G s t hD hirr hst
  obtain ⟨x, w, u1, core_arithmetic_eq_lem_20322, m0, hx, hx0, hw0, hm0, h_step_hyp_22856, matrixLinearDef_1608, matrix_linear_eq_lem_2540, matrix_linear_eq_lem_6136, artin_galois_eq_lem_9990, matrix_linear_le_lem_2338, h_le_hyp_734⟩ :=
    finrank_lt_lem_80 (2 * N) F S (t + j) Y (by omega) hφ
      (fun v h_mem_hyp_2832 => (Valuation.map_add _ _ _).trans (max_le (core_arithmetic_eq_lem_15176 v h_mem_hyp_2832) (by
        simpa using v.valuation_le_one (K := F) (j : 𝓞 F)))) (by linarith)
  have hsub := witt_subspace_le_of_finrank_lem t hj
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := fun Λ h₁ h₂ => core_arithmetic_le_of_deriv_lem matrix_linear_eq_lem_2734 mvpoly_poly_supp_mem_lem_78 ha hN h_coeff_eq_hyp_48 (Λ := Λ) h₁ h₂ h_le_hyp_12454.ne (t := t + j)
  have h_step_hyp_30152 := fun Λ L h₁ => polynomial_rings_le_lem_512 a N F ArtinGaloisNs1534 s' (t + j) x w u1 core_arithmetic_eq_lem_20322 m0 Λ L ha hN h_coeff_eq_hyp_48 h₁ matrix_linear_exists_lem_288 hx h_step_hyp_22856
  have h_step_hyp_58940 := fun z Λ L => matrix_linear_le_lem_1824 a N 0 F ArtinGaloisNs1534 m0 z Λ L h_coeff_eq_hyp_48 h_le_hyp_12454 h_step_hyp_49870
  generalize AbcStatement.ht (t + j) = h at matrixLinearDef_1608 matrix_linear_eq_lem_2540 matrix_linear_eq_lem_6136 artin_galois_eq_lem_9990 h_le_hyp_734 hsub witt_subspace_prop_of_mvpoly_poly_lem_138
  generalize ((max a 1 : ℕ) : ℝ) = μ at h_step_hyp_33440 h_step_hyp_23764
  generalize ArtinGaloisStruct12 a N 1 = B at hlt hB0 val_fld_3706 h_le_hyp_1628 h_step_hyp_16512 hBN h_step_hyp_30772 h_sum_hyp_130 h_step_hyp_33440 supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_58940 h_step_hyp_30152 witt_subspace_prop_of_mvpoly_poly_lem_138
  have hB : 100 ≤ B := by linarith
  have h_le_hyp_11368 : 1 ≤ Y := by linarith
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hh : B ^ 17 * (Q + 1) * Y + T ≤ h := by
    have a₂ : Y ≤ B ^ 17 * (Q + 1) * Y :=
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
    have a₃ : 100 * (B ^ 17 * (Q + 1) * Y) ≤ B ^ 18 * (Q + 1) * Y := by
      rw [show B ^ 18 * (Q + 1) * Y = B * (B ^ 17 * (Q + 1) * Y) by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  obtain ⟨n₁, n₂, n₃, n₄, h_le_hyp_5288, h_le_hyp_4538⟩ := core_arithmetic_le_lem_5942 hB h_le_hyp_11368 hQ (show B ^ 17 * (Q + 1) * Y ≤ h by linarith)
  have h_step_hyp_25520 : T ≤ h := le_trans (le_add_of_nonneg_left (by positivity)) hh
  have val_fld_4140 : 10 * ((2 * N : ℕ) : ℝ) * Y ≤ B ^ 3 * Y :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ three_ne_zero hB0 val_fld_3706) (by linarith)).trans n₁
  have hbd' : AbelianHeightsNs314 ArtinGaloisNs1534 (B ^ 3 * Y) := fun i j =>
    (supp_coeff_le_of_mvpoly_poly_lem_80 i j).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h_le_hyp_7516 : Y ≤ B ^ 3 * Y := (le_mul_of_one_le_left (by linarith) (by linarith)).trans n₁
  generalize B ^ 3 * Y = Λ at n₁ n₂ n₃ n₄ h_le_hyp_5288 h_le_hyp_4538 val_fld_4140 hbd' h_le_hyp_7516
  have h_le_hyp_7142 : 1 ≤ Λ := by linarith
  have hdisc : (norm_integral_eq_of_measurable_lem (up ArtinGaloisNs1534) (derivative (up ArtinGaloisNs1534))).eval (t + j) ≠ 0 := fun h' => by
    have b₁ := witt_subspace_prop_of_mvpoly_poly_lem_138 Λ hbd' (by linarith) h'
    have b₂ := mul_le_mul_of_nonneg_right h_le_hyp_1628 (show 0 ≤ 1 + B ^ 4 * (1 + 2 * Λ) by positivity)
    linarith
  push_cast at matrix_linear_eq_lem_2540
  have h_le_hyp_10018 : logHeightFinrankDef_2 x ≤ h + Λ := by linarith
  have h_le_hyp_3968 : 2 * N * logHeightFinrankDef_2 w ≤ h + Λ := by push_cast at val_fld_4140; linarith
  obtain ⟨y, IsMatrixSumEqPred2, hρ⟩ := h_step_hyp_30152 Λ (h + Λ) hbd' h_le_hyp_10018 h_le_hyp_3968 (by linarith)
  have hquot : (x : F) / (w : F) ^ (2 * N) = t + j := by
    rw [hx, mul_div_cancel_right₀ _ (pow_ne_zero _ (RingOfIntegers.coe_ne_zero_iff.2 hw0))]
  obtain ⟨M, prop_fld_1538, sM, hp⟩ := h_step_hyp_58940 ![x, y, w, u1, core_arithmetic_eq_lem_20322] Λ (h + Λ) hbd' (by simp; linarith) (by linarith) h_le_hyp_10018 h_le_hyp_3968 hx0 hw0 hm0
    (by change eval ((x : F) / (w : F) ^ (2 * N)) _ ≠ 0; rw [hquot]; exact hdisc) fun q => (hρ q).2.2
  have hya : 2 * Λ ≤ a * (2 * Λ) := le_mul_of_one_le_left (by linarith) ha'
  exact witt_subspace_prop_lem_206 hE hC ha hN hB h_le_hyp_7142 n₃ n₄ h_step_hyp_25520 h_step_hyp_30772 h_sum_hyp_130 h_step_hyp_33440 h_step_hyp_23764 h_le_hyp_10018 (by linarith) h_le_hyp_3968
    (by linarith) (by linarith) h_le_hyp_734
    (fun q => ⟨(hρ q).1, fun m => ((hρ q).2.1 m).trans (by linarith), (hρ q).2.2⟩) hx0 prop_fld_1538 (by linarith) hp

end Arithmetic2.IntegralPoints.AllDegrees
