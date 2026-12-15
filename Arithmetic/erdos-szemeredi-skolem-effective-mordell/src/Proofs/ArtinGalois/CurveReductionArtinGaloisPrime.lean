module
public import Proofs.ArtinGalois.CurveReductionProdEqSum
public import Proofs.ArtinGalois.CurveReductionPrimeExistsPred196
public import Proofs.MatrixLinear.CurveReductionSubmoduleSumMem

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) {f : CoreArithmeticStruct508 s.σ.g → X.K}

theorem artin_galois_prop_of_prime_spectrum_sum_lem_2 (hT : CoreArithmeticStruct80) {Q : ℝ} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
      ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 4) 4, ∃ c : Fin (coreArithmeticDef_1262 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : ArtinGaloisNs1850 s, ∀ (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → X.F) (abs_eq_lem_636 : X.F) pivot,
      C.ArtinGaloisNs290 f t (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636) ((s.σ.coreArithmeticDef_362 * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
        r ^ (s.σ.coreArithmeticDef_362 * s.β.d - 1)) pivot l := by
  classical
  have h_mem_hyp_3670 : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1 := fun i => MatrixLinearNs2866.artin_galois_mem_lem_704 ((hf i.1).mem i.2)
  have hat : (C.mvpolyPolyDef_368 hT).prime_spectrum_fld_2 l = primeSpectrumAbsDef (C.infPlaceFinPlacePrimeSpectrumDef l) := by
    simp [ArtinGaloisNs1470.mvpolyPolyDef_368, hl]
  have hb := hf (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs2866.matrix_sum_exists_of_lin_indep_submodule_lem (C.witt_subspace_prop_lem_730 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, h_step_hyp_58940, h_eq_hyp_7388, h_step_hyp_45128, hidx, h_inj_hyp_258⟩ := ArtinGaloisNs1850.prod_eq_of_sum_lem_20 (s := s) false false
    (L := primeSpectrumAbsDef (C.infPlaceFinPlacePrimeSpectrumDef l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.artin_galois_le_lem_612.1
  refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
  have mvpoly_poly_supp_mem_lem_114 : ∀ a, t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 (s.coreArithmeticDef_560 a) = 1 := fun a => by simp [ArtinGaloisNs1850.tensorLiouvilleDef_6, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_eq_hyp_7388] at hη
    rcases c' with i' | _ | _
    · simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, h_step_hyp_58940, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, one_smul]
      exact C.witt_subspace_mem_of_prime_spectrum_lem hη
  obtain ⟨N, hN1, hNM⟩ := C.artin_galois_exists_of_matrix_coeff_lem h_mem_hyp_3670 t (sc := t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636) (fun a => by rw [mvpoly_poly_supp_mem_lem_114]; exact one_ne_zero) (M := M) (by
    have h_eq_hyp_8270 : (Matrix.of fun e a => ((C.matrixDef_10 (t.line e)).artinGaloisDef_116
        ((C.matrixDef_10 (t.line e)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c • C.artin_galois_prop_lem_426 f (t.line e) c) ^ (t.polynomialRingsDef_1234 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.mvpolyPolyDef_368 hT).frame (c e)).primeSpectrumSubmoduleCoeffDef 4 (fun a => f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_inj_hyp_258 X.K (fun c => t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c • C.artin_galois_prop_lem_426 f (t.line e) c) e]
      simp only [mvpoly_poly_supp_mem_lem_114, one_smul, hidx, h_step_hyp_45128, Frame.primeSpectrumSubmoduleCoeffDef]
      rfl
    rw [h_eq_hyp_8270]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [mvpoly_poly_supp_mem_lem_114, one_mul] at h
  rw [mvpoly_poly_supp_mem_lem_114, mul_one, h]
  exact core_arithmetic_eq_lem_15176 pivot j

private theorem val_le_lem_128 (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem ArtinGaloisNs290.polynomial_rings_eq_lem_82 {t : ArtinGaloisNs1850 s} {sc : CoreArithmeticStruct444 s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.ArtinGaloisNs290 f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.ArtinGaloisNs290 f t sc (w * z) pivot l := by
  obtain ⟨N, hN, core_arithmetic_eq_lem_15176⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (core_arithmetic_eq_lem_15176 j)⟩

private theorem artin_galois_prop_of_sum_lem_52 {J : ℝ} (he : X.CoreArithmeticNs26 J e) (hT : CoreArithmeticStruct80) {Q : ℝ}
    {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
      ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 4) 4, ∃ c : Fin (coreArithmeticDef_1262 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : ArtinGaloisNs1850 s, ∀ (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → X.F) (abs_eq_lem_636 : X.F) pivot,
      C.ArtinGaloisNs290 f t (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.CoreArithmeticStruct60 := .inl (C.pair l).1 with hc₀
  have hat : (C.mvpolyPolyDef_368 hT).prime_spectrum_fld_2 l = {c₀} := by simp [ArtinGaloisNs1470.mvpolyPolyDef_368, hl, c₀]
  have hW := C.artin_galois_prop_lem_800 he hl
  have hb := hf (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs2866.matrix_exists_of_lin_indep_submodule_lem (C.witt_subspace_prop_lem_730 hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.witt_subspace_eq_lem_1958 c₀)
  obtain ⟨t, hinf, h_step_hyp_58940, h_eq_hyp_7388, h_step_hyp_45128, hidx, h_inj_hyp_258⟩ := ArtinGaloisNs1850.convex_measure_eq_lem_4896 (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.nat_deg_abs_le_lem_26 c₀))
    (i := i) fun e => (hji e).2.trans s.artin_galois_le_lem_612.2.1
  refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
  have mvpoly_poly_supp_mem_lem_114 : ∀ c, t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c = 1 := by
    rintro (c | _ | _) <;> simp [ArtinGaloisNs1850.tensorLiouvilleDef_6, hinf, h_step_hyp_58940]
  have h_mem_hyp_3670 : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1 := fun i => MatrixLinearNs2866.artin_galois_mem_lem_704 ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [h_eq_hyp_7388, Set.mem_singleton_iff] at hη
    subst hη
    rw [mvpoly_poly_supp_mem_lem_114, one_smul]
    rcases c' with i' | _ | _
    · exact (MatrixLinearNs2866.prime_spectrum_submodule_iff_lem.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.artin_galois_mem_lem_1272
    · exact C.artin_galois_mem_lem_388 he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.artin_galois_exists_of_matrix_coeff_lem h_mem_hyp_3670 t (sc := t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636)
    (fun a => by rw [mvpoly_poly_supp_mem_lem_114]; exact one_ne_zero) (M := M) (by
    have h_eq_hyp_8270 : (Matrix.of fun e a => ((C.matrixDef_10 (t.line e)).artinGaloisDef_116
        ((C.matrixDef_10 (t.line e)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c • C.artin_galois_prop_lem_426 f (t.line e) c) ^ (t.polynomialRingsDef_1234 e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.mvpolyPolyDef_368 hT).frame c₀).artinGaloisDef_116 (((C.mvpolyPolyDef_368 hT).frame c₀).triv 4
          (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) * C.artinGaloisDef_428 (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [h_inj_hyp_258 X.K (fun c => t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636 c • C.artin_galois_prop_lem_426 f (t.line e) c) e]
      simp only [mvpoly_poly_supp_mem_lem_114, one_smul, hidx, h_step_hyp_45128]
      rfl
    rw [h_eq_hyp_8270]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [mvpoly_poly_supp_mem_lem_114, one_mul] at h
  rw [mvpoly_poly_supp_mem_lem_114, mul_one, h]
  exact core_arithmetic_eq_lem_15176 pivot j

theorem artin_galois_prop_of_prime_spectrum_sum_lem {J : ℝ} (he : X.CoreArithmeticNs26 J e) (hT : CoreArithmeticStruct80) {Q : ℝ} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
      ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 4) 4, ∃ c : Fin (coreArithmeticDef_1262 s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : ArtinGaloisNs1850 s, ∀ (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → X.F) (abs_eq_lem_636 : X.F) pivot,
      C.ArtinGaloisNs290 f t (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', h_step_hyp_43518, -, hN'⟩ := (hf (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.artin_galois_prop_of_sum_lem_52 he hT hf h_step_hyp_43518.ne' hN' hl
    refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
    convert (ht A tendsto_eq_lem_514 abs_eq_lem_636 pivot).polynomial_rings_eq_lem_82 C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.artin_galois_prop_of_sum_lem_52 he hT hf hN₀ hN hl
    refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
    convert (ht A tendsto_eq_lem_514 abs_eq_lem_636 pivot).polynomial_rings_eq_lem_82 C (val_le_lem_128 l n) using 1
    push_cast
    rfl

private theorem artin_galois_le_lem_910 (s : ArtinGaloisNs502) : 1 ≤ s.σ.coreArithmeticDef_362 * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.coreArithmeticDef_362 := by unfold WittSubspaceNs8.coreArithmeticDef_362; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem ideal_norm_ideal_log_le_lem_8 (X : SchemesCurvesNs262 s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have coeff_ne_zero_of_val_lem : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have h_step_hyp_6262 : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod coeff_ne_zero_of_val_lem]
  simp only [SchemesCurvesNs262.size, conductorSize, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem artin_galois_prop_of_log_lem_4 {J : ℝ} (he : X.CoreArithmeticNs26 J e) (hT : CoreArithmeticStruct80) {Q : ℝ} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
      ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.coreArithmeticDef_362 * s.β.d).factorial +
        (s.σ.coreArithmeticDef_362 * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : ArtinGaloisNs1850 s, ∀ (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → X.F) (abs_eq_lem_636 : X.F) pivot,
        C.ArtinGaloisNs290 f t (t.tensorLiouvilleDef_6 A tendsto_eq_lem_514 abs_eq_lem_636) U pivot l := by
  classical
  have hb := hf (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, h_step_hyp_5816, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.coreArithmeticDef_362 * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (artin_galois_le_lem_910 s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.coreArithmeticDef_362 * s.β.d).factorial * N₀ ^ (s.σ.coreArithmeticDef_362 * s.β.d) * r ^ (s.σ.coreArithmeticDef_362 * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have h_log_le_hyp_632 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) h_step_hyp_5816
    have h_log_le_hyp_756 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have h_log_hyp_230 : Real.log r ≤ d * X.size := ideal_norm_ideal_log_le_lem_8 X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have h_sum_eq_hyp_28 : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 h_sum_eq_hyp_28
    obtain ⟨t, ht⟩ := C.artin_galois_prop_of_prime_spectrum_sum_lem_2 hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
    convert ht A tendsto_eq_lem_514 abs_eq_lem_636 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.artin_galois_prop_of_prime_spectrum_sum_lem he hT hf hN hl
      ((s.σ.coreArithmeticDef_362 * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A tendsto_eq_lem_514 abs_eq_lem_636 pivot => ?_⟩
    convert ht A tendsto_eq_lem_514 abs_eq_lem_636 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
