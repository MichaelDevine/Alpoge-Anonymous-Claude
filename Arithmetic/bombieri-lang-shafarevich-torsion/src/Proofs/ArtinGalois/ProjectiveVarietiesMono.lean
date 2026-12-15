import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.SmoothHypersurfacesArtinGaloisNs42

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties
open MvPolynomial NumberField Module
open SmoothHypersurfaces (PolynomialRingsNs56 PolynomialRingsNs10)
open SmoothHypersurfaces.MatrixLinearNs1876 (ArtinGaloisNs42 val_eq_lem_340 val_eq_lem_84)

namespace ArtinGaloisNs448
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : PolynomialRingsNs56 H x) (l : H ≤ H') : PolynomialRingsNs56 H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : PolynomialRingsNs56 H x) (f : L →+* L) : PolynomialRingsNs56 H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : PolynomialRingsNs56 H x) (l : 1 ≤ H) : PolynomialRingsNs10 H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, PolynomialRingsNs10 H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => matrix_linear_eq_lem_4104 i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [mvpoly_poly_eq_lem_1986 i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (polynomial_rings_eq_lem_4406 i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem artin_galois_eq_of_matrix_lem_60 (coreArithmeticDef_2492 : IsCoeffEqPred10) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : PolynomialRingsNs1434 s N L) :
    matrixSumMatrixDef_20 ((h⁻¹).val * w) (matrixSumMatrixDef_20 h.val F) = matrixSumMatrixDef_20 w F := by
  rw [(coreArithmeticDef_2492 s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem matrix_linear_prop_of_matrix_lem (coreArithmeticDef_2492 : IsCoeffEqPred10) (sh : SmoothHypersurfaces.LogHeightFinrankLogStruct) (de : SmoothHypersurfaces.PolynomialRingsNs70) (convexMeasureDef_662 : IsComplexAnalyticIffPred2) (fl : IsValExistsPred22) (sf : IsMatrixLinearLtPred20) (sum_prop_of_coeff_lem : IsFinrankDetCoeffExistsPred)
    (ta : ArtinGaloisNs2378) (sl : IsTendstoCoeffNormIffPred) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ h_step_hyp_20200 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : PolynomialRingsNs1434 s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → ComplexAnalyticNs74 n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → IsMatrixLinearEqPred534 n d a b O F) →
      (∀ α, PolynomialRingsNs56 H ((matrixSumMatrixDef_20 h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, PolynomialRingsNs56 (c₂ * (H + h_step_hyp_20200 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((matrixSumMatrixDef_20 g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := sum_prop_of_coeff_lem s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨h_step_hyp_20200, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, h_step_hyp_20200, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := by linarith
  have hF' : ComplexAnalyticNs74 n d a b (map (algebraMap K L) F) := ((convexMeasureDef_662 s N n d a b K F).2 L _).2 hF
  have hF0 : ComplexAnalyticNs74 n d a b (matrixSumMatrixDef_20 h.val (map (algebraMap K L) F)) := (((convexMeasureDef_662 s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, PolynomialRingsNs10 (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have norm_sum_le_lem_4 : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : matrixSumMatrixDef_20 u.val (matrixSumMatrixDef_20 h.val (map (algebraMap K L) F)) = map f (matrixSumMatrixDef_20 h.val (map (algebraMap K L) F)) := by
      rw [norm_sum_le_lem_4, artin_galois_eq_of_matrix_lem_60 coreArithmeticDef_2492, ((coreArithmeticDef_2492 s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.matrix_linear_eq_zero_lem_420 hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, h_le_hyp_12488, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := val_eq_lem_84 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.matrix_linear_eq_zero_lem_420 (((fl s N n d a b K _ F hF.matrix_linear_eq_zero_lem_420).2.2
      (hG _ (val_eq_lem_340 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((coreArithmeticDef_2492 s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← artin_galois_eq_of_matrix_lem_60 coreArithmeticDef_2492 h]
  refine (h2 L _ _ hF0.matrix_linear_eq_zero_lem_420 (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 h_le_hyp_12488 (Nat.cast_nonneg D) (by positivity)
  have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ h_step_hyp_20200 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at h_dvd_hyp_98 ⊢
  linarith

end ArtinGaloisNs448

theorem artin_galois_prop_lem_1722 : CoreArithmeticStruct302 → SmoothHypersurfaces.PrimeSpectrumIdealValStruct2 → SmoothHypersurfaces.LogHeightFinrankLogStruct → SmoothHypersurfaces.PolynomialRingsNs70 → SmoothHypersurfaces.IsGaloisFinrankExistsPred2 → IsComplexAnalyticIffPred2 → IsValExistsPred22 → IsMatrixLinearLtPred20 → IsValExistsPred94 →
    IsFinrankDetCoeffExistsPred → ArtinGaloisNs2378 → IsTendstoCoeffNormIffPred → ∀ a b, 0 < a → IsFinrankValExistsPred6 a b → WittSubspaceNs344 a b := by
  intro k _ sh de polyDef_88 convexMeasureDef_662 fl sf fg sum_prop_of_coeff_lem ta sl a b ha ge s N n d r
  have coreArithmeticDef_2492 := k.matrixSumMatrixDef_20
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := polyDef_88 c₀
  obtain ⟨c₆, core_arithmetic_eq_lem_23628⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, h_step_hyp_20200, h3⟩ := ArtinGaloisNs448.matrix_linear_prop_of_matrix_lem coreArithmeticDef_2492 sh de convexMeasureDef_662 fl sf sum_prop_of_coeff_lem ta sl ha b s N n d c₁
  have h_step_hyp_51980 : ArtinGaloisNs42 fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (ArtinGaloisNs42.const c₆).mul (((ArtinGaloisNs42.const c₀).mul (((ArtinGaloisNs42.const q).mul ArtinGaloisNs42.polynomial_rings_eq_lem_6).pow c₀)).pow c₆)
  have core_arithmetic_ne_zero_lem_70 := (ArtinGaloisNs42.const c₃).mul (h_step_hyp_51980.pow c₃)
  obtain ⟨c, hc⟩ := (ArtinGaloisNs42.const c₂).mul ((h_step_hyp_51980.add (((((ArtinGaloisNs42.const h_step_hyp_20200).mul (((ArtinGaloisNs42.const 1).add core_arithmetic_ne_zero_lem_70).pow (c₁ * (N * N)))).mul
    ((ArtinGaloisNs42.const c₄).mul (h_step_hyp_51980.pow c₄))).mul ArtinGaloisNs42.polynomial_rings_eq_lem_6).mul core_arithmetic_ne_zero_lem_70)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := val_eq_lem_84 O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, h_eq_hyp_8870, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : IsSuppSubsetPred d (map (algebraMap K L') F) := ((coreArithmeticDef_2492 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.matrix_linear_eq_zero_lem_420
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : matrixSumMatrixDef_20 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (matrixSumMatrixDef_20 g.val (map (algebraMap K L) F)) := by
    rw [((coreArithmeticDef_2492 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_step_hyp_11214, hT⟩ := (core_arithmetic_eq_lem_23628 L' (matrixSumMatrixDef_20 g'.val (map (algebraMap K L') F)) _ (((coreArithmeticDef_2492 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((coreArithmeticDef_2492 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_step_hyp_11214) hF hG hT
  exact ⟨γ, fun α => ArtinGaloisNs448.mono (hγ α) (hc _ hX).2⟩

end ProjectiveVarieties
