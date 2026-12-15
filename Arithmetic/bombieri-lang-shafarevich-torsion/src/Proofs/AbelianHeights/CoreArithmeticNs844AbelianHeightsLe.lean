import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients
import Proofs.AbelianHeights.CoreArithmeticNs3310BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.PointBounds.CoreArithmeticNs844
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm
open Arithmetic2.V.WittSubspaceNs1084 (CombinatoricsGraphNs824 IsFinrankAbsSumExistsPred2 CombinatoricsGraphNs30)

private theorem abelian_heights_le_of_log_lem_6 {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (h_mem_hyp_3848 : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT core_arithmetic_exists_lem_828.le
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem abelian_heights_prop_of_mvpoly_poly_lem_100 (hsum : CombinatoricsGraphNs824) (h_card_hyp_132 : IsFinrankAbsSumExistsPred2) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (h_eq_hyp_7050 : IsWittSubspaceExistsPred260 a G) (hBC : IsWittSubspaceExistsPred70 G) (h_mem_hyp_2840 : AbelianHeightsNs92 E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : CombinatoricsGraphNs30 P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (h_sum_hyp_218 : IsWittSubspaceEqPred632 P T) (h_le_hyp_15198 : IsWittSubspaceLePred70 g P T)
    (h𝒞 : IsWittSubspaceLePred178 g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : Specialises P.x y) (ha : P.M + 1 ≤ a) (h_le_hyp_13138 : g ≤ G g) (h_step_hyp_40434 : G (G g) ≤ C)
    (h_step_hyp_22614 : E g ≤ C) (val_fld_5594 : 0 ≤ artinGaloisDef_10 C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * artinGaloisDef_10 (E g) F + (m + 2) * R ≤ artinGaloisDef_10 C F) :
    Exceptional C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + artinGaloisDef_10 C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have h_mem_hyp_1064 := h_card_hyp_132 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_mem_hyp_1064.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases h_eq_hyp_7050 (G g) P T ha (Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.abelian_heights_prop_lem_648 h_le_hyp_13138 h_le_hyp_15198) F y hy with hex | ⟨z, h_step_hyp_31988, hzx⟩
  · exact .inl (Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.abelian_heights_prop_lem_178 h_step_hyp_40434 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, h_le_hyp_668, h_mem_hyp_2654, hR, hu, matrix_eq_zero_lem_168, hb⟩ := hBC g P T m k N f 𝒞 hf h_le_hyp_15198 h_sum_hyp_218 h𝒞
  rcases h_mem_hyp_2840 g P T (Fin n) u h_le_hyp_15198 h_sum_hyp_218 (by simpa using hn) hu matrix_eq_zero_lem_168 F z h_step_hyp_31988 with hex | hfr
  · refine .inl (Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.abelian_heights_prop_lem_178 h_step_hyp_22614 ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, h_card_hyp_38, h_eq_hyp_7570, hg, IsArtinGaloisLePred110, h_fin_place_finite_hyp_6, hloc⟩ := hb F z h_step_hyp_31988
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => h_step_hyp_31988 _ (h_mem_hyp_2654 i)
  have h_step_hyp_53576 : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have h_step_hyp_10702 : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.artin_galois_mem_lem_24 z (h_step_hyp_53576 i).1 (hfA j),
      Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.artin_galois_mem_lem_24 z (h_step_hyp_53576 j).1 (hfA i), (h_step_hyp_53576 i).2, (h_step_hyp_53576 j).2] at this
  have hpf := Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsBoundsNs.log_height_le_lem_92 hy0 h_step_hyp_10702
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have h_step_hyp_6654 := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.matrixDetDef_90 (u a))) (fun a i => z.val (u a i)) (WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) h_card_hyp_38 h_eq_hyp_7570 (h_mem_hyp_1064.2.2 hg) hloc
  have matrix_eq_lem_1888 : ∑ l : Fin m, infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β)))
      (fun β i => z.val (u β i)) (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * artinGaloisDef_10 (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * artinGaloisDef_10 (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_mem_hyp_1064.1]
  exact abelian_heights_le_of_log_lem_6 hd hh hR hm (hpf.trans h_step_hyp_6654) matrix_eq_lem_1888 (hC R h_le_hyp_668)

end Arithmetic2.PointBounds.CoreArithmeticNs844
