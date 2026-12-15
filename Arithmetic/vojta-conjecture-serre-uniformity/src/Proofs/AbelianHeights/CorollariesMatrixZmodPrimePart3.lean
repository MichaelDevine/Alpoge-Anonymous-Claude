module
public import Proofs.WittSubspace.CorollariesInfPlaceProdPart2
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.WittSubspace.CorollariesFinPlaceIdeal
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart2
public import Proofs.ArtinGalois.CorollariesArtinGaloisPrime
public import Proofs.AbelianHeights.CorollariesTorsionAbelianHeightsEqPart3
public import Proofs.AbelianHeights.CorollariesOrderAbelianHeightsEqPart2
public import Proofs.AbelianHeights.CorollariesTorsionIdealPrimeSpectrumPart2
public import Proofs.AbelianHeights.CorollariesHelpersLePrimeSpectrumPart3
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart7
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart30
public import Proofs.ArtinGalois.CorollariesArtinGalois3092
public import Proofs.CoreArithmetic.CorollariesMatrixPrimeCard
public import Proofs.CoreArithmetic.CorollariesZmodNeZeroPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_hyp_25920

variable {p : ℕ} [Fact p.Prime]

private lemma matrix_zmod_prop_of_prime_lem {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (matrix_linear_eq_zero_lem_1192 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), AbelianHeightsOrderNs e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (matrix_linear_eq_zero_lem_1192 _ ?_)
    have core_arithmetic_eq_lem_15176 : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, core_arithmetic_eq_lem_15176, map_zero, map_zero]
  choose f hf using hmem
  have matrix_linear_le_lem_250 : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f matrix_linear_le_lem_250
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

private lemma abelian_heights_prop_of_matrix_inj_lem {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : AbelianHeightsOrderNs e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma zmod_ne_of_matrix_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma zmod_ne_zero_lem_60 (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end h_step_hyp_25920

section WittSubspaceStruct284

private lemma abelian_heights_prop_of_prime_spectrum_lem_58 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : PrimeSpectrumMatrixDetStruct p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    PrimeSpectrumMatrixDetStruct p A N ρ j₁ j₂ w g' := by
  unfold PrimeSpectrumMatrixDetStruct at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma abelian_heights_le_lem_748 {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma abelian_heights_le_lem_1042 {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ abelianHeightsDef_494 p := by
  unfold abelianHeightsDef_494
  have h3 := abelian_heights_le_lem_748 hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma abelian_heights_le_lem_346 {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ abelianHeightsDef_514 p := by
  unfold abelianHeightsDef_514
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

private lemma val_iff_of_prime_spectrum_lem_6 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ valPrimeSpectrumDef_6 v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  · rw [valPrimeSpectrumDef_6, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma abelian_heights_le_of_prime_spectrum_lem_28 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < valPrimeSpectrumDef_6 v (j - 1728)) : 0 ≤ valPrimeSpectrumDef_6 v j := by
  by_contra hneg
  rw [not_le, ← val_iff_of_prime_spectrum_lem_6] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : valPrimeSpectrumDef_6 v (j - 1728) < 0 := by
    rw [← val_iff_of_prime_spectrum_lem_6, heq]
    exact hneg
  omega

end WittSubspaceStruct284

theorem abelian_heights_prop_lem_326 (h_step_hyp_44320 : WittSubspaceFactorsNs) (h_step_hyp_38192 : PrimeSpectrumIdealNormIdealStruct22) (h_step_hyp_22760 : IsMatrixPrimeCardExistsPred2)
    (h_step_hyp_44922 : PrimeProdZmodStruct)
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_34676 : IsPrimeZmodExistsPred10) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    (h_step_hyp_40032 : IsMatrixDetPrimeExistsPred6) (h_step_hyp_11294 : IsMatrixDetPrimeEqZeroPred) : IsAbelianHeightsEqPred252 := by
  intro h_step_hyp_58680 F _ _ W σ p M hΔ h_step_hyp_40274 hpp h_le_hyp_2166 hM1 hMp h_step_hyp_12804
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, CoreArithmeticNs2910, e, τ, h_prod_ne_zero_hyp_6, -, hζ, hι, hdiag, hbasis, h_step_hyp_7594, hcyc, hlift⟩ :=
    h_step_hyp_44320 F W W σ p hΔ hΔ hp
  obtain ⟨h_mem_hyp_2746, -⟩ := hdiag rfl
  subst h_prod_ne_zero_hyp_6
  let P : IsMvpolyPolyInfPlaceExistsPred4 F L (CoreArithmeticNs2910 0) p ι ζ :=
    { e := e 0, inj_eq_lem_460 := (hbasis 0).1, prop_fld_1518 := (hbasis 0).2, τ := τ 0,
      lattice := h_step_hyp_7594 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := zmod_mem_of_prime_inj_lem h_step_hyp_44922 hΔ (by omega : 3 ≤ p) P.e P.inj_eq_lem_460 P.prop_fld_1518 h_step_hyp_12804
  obtain ⟨m, a, J, h_le_hyp_2342, h_le_hyp_7954, h_step_hyp_22504⟩ := matrix_det_zmod_exists_lem h_step_hyp_22760 (by omega) (zmodZmodDef_34 P.e) hG
  have h_eq_hyp_1168 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, h_step_hyp_29034, -⟩ := h_step_hyp_7594 0
    rw [hι] at hΛ
    exact abelian_heights_eq_of_matrix_lem_4 (CoreArithmeticNs2910 0) σ h_step_hyp_40274 Λ hΛ (τ 0) h_step_hyp_29034
  set S := IsPrimeSpectrumAbsEqZeroPred M p (jInv (CoreArithmeticNs2910 0)) with hS
  have h_le_hyp_3990 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_mem_hyp_1586 : ∀ w v, v ∈ S → IsPrimeSpectrumIdealPrimeSpectrumEqPred w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w g ∧
        AbelianHeightsOrderNs P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨h_le_hyp_9886, h_step_hyp_59630 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, h_step_hyp_30152⟩ := abelian_heights_prop_of_prime_lem_50 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
        h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ hp hζ P hwv h_le_hyp_9886 ⟨h_step_hyp_59630.1, by omega⟩
      exact ⟨g, X, hg, hX, zmod_ne_of_matrix_lem h_step_hyp_30152⟩
    · exact abelian_heights_prop_of_prime_spectrum_prime_lem_10 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ hp hζ P hwv
        h_le_hyp_9886 hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), IsInertiaAt w g ∧
      AbelianHeightsOrderNs P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → IsPrimeSpectrumIdealPrimeSpectrumEqPred w v → ∃ k, good k w := by
    intro w v core_arithmetic_eq_lem_15176 hwv
    obtain ⟨g, X, hg, hX, hns⟩ := h_mem_hyp_1586 w v core_arithmetic_eq_lem_15176 hwv
    have hu := abelian_heights_prop_of_matrix_inj_lem P.e P.inj_eq_lem_460 hX
    have hmem : hu.unit ∈ zmodZmodDef_34 P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := h_step_hyp_22504 hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with h_step_hyp_14522
  have hγ : 0 ≤ γ := by positivity
  have h_step_hyp_57742 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v
      then γ * primeSpectrumIdealPrimeSpectrumDef (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (jInv (CoreArithmeticNs2910 0)) + ht (jInv (CoreArithmeticNs2910 0)) + log p ^ 3) := by
    intro k
    obtain ⟨h_lt_hyp_1466, h_step_hyp_62786, ha, hdet'⟩ := h_le_hyp_7954 k
    obtain ⟨ψ, h_step_hyp_45494⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have diff_det_eq_of_matrix_lem_6 : ψ.det ≠ 0 := h_step_hyp_45494 ▸ hdet'
    have ha0 := zmod_ne_zero_lem_60 hp ha
    have h2 := zmod_ne_zero_lem_60 (p := p) hp (Or.inr rfl)
    have h_step_hyp_16706 : ψ.trace = a k * 2 := by
      rw [h_step_hyp_45494, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h_step_hyp_62786]
      simp
    have h_step_hyp_29164 : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [h_step_hyp_45494] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have h_eq_zero_hyp_110 : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [h_step_hyp_62786, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 h_eq_zero_hyp_110 with h | h
      · exact h_lt_hyp_1466 (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        IsPrimeSpectrumZmodMatrixExistsPred ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have h_le_hyp_10318 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [h_step_hyp_16706, h_step_hyp_45494]
        module
      rw [h_le_hyp_10318, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := h_step_hyp_58680 p ψ.det hp diff_det_eq_of_matrix_lem_6
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← h_mem_hyp_2746] at hρ
    have h_step_hyp_14068 : R ψ (τ 0) (τ 0) ≠ 0 :=
      abelian_heights_ne_zero_of_matrix_det_lem hR ψ rfl (by rw [h_step_hyp_16706]; exact mul_ne_zero ha0 h2) h_step_hyp_29164 (τ 0) h_eq_hyp_1168
    have h_lt_hyp_894 : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact h_step_hyp_14068 hρ.symm
    have h_eq_hyp_1620 : ∀ w, good k w → ∀ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v →
        PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv (CoreArithmeticNs2910 0))) (algebraMap F L (jInv (CoreArithmeticNs2910 0))) w
          (γ * primeSpectrumIdealPrimeSpectrumDef (F := F) w) := by
      intro w h_step_hyp_58940 v core_arithmetic_eq_lem_15176 hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := h_step_hyp_58940
      have h_eq_hyp_1154 : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          IsInertiaAt w g' ∧ AbelianHeightsOrderNs P.e g' M₁ ∧ AbelianHeightsOrderNs P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ IsPrimeSpectrumZmodMatrixExistsPred ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨h_le_hyp_9886, h_step_hyp_59630 | hell⟩ := core_arithmetic_eq_lem_15176
      · refine abelian_heights_prop_of_prime_spectrum_lem_58 (abelian_heights_prop_of_prime_lem_18 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
          h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ hΔ hp hζ P P hR ψ rfl diff_det_eq_of_matrix_lem_6 ρ hρ h_lt_hyp_894 hwv h_le_hyp_9886 M hMp h_step_hyp_59630 h_step_hyp_59630 h_eq_hyp_1154) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_346 hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ valPrimeSpectrumDef_6 v (jInv (CoreArithmeticNs2910 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact abelian_heights_le_of_prime_spectrum_lem_28 h.1
        have hspec : IsPrimeSpectrumLtPred v (jInv (CoreArithmeticNs2910 0)) := Or.inr hell
        refine abelian_heights_prop_of_prime_spectrum_lem_58 (abelian_heights_prop_lem_74 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
          h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 h_step_hyp_40032 h_step_hyp_11294 hΔ hΔ h_le_hyp_2166 hζ P P hR ψ rfl diff_det_eq_of_matrix_lem_6 ρ hρ h_lt_hyp_894 hwv h_le_hyp_9886 h₁ h₁
          (Or.inl hspec) h_eq_hyp_1154 (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_1042 h_le_hyp_2166) (Nat.cast_nonneg _)
    have h_step_hyp_56518 := h_step_hyp_38192 L ρ (algebraMap F L (jInv (CoreArithmeticNs2910 0))) (algebraMap F L (jInv (CoreArithmeticNs2910 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, IsPrimeSpectrumIdealPrimeSpectrumEqPred w v
        then γ * primeSpectrumIdealPrimeSpectrumDef (F := F) w else 0)
      hpp hR.pos.1 hR.pole h_lt_hyp_894
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨h_step_hyp_58940, v, core_arithmetic_eq_lem_15176, hwv⟩ := hw
          exact h_eq_hyp_1620 w h_step_hyp_58940 v core_arithmetic_eq_lem_15176 hwv
        · unfold PrimeSpectrumMatrixDetStruct
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_hyp_702⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [h_lt_hyp_702]
        exact hsize)
    rw [witt_subspace_eq_lem_1716] at h_step_hyp_56518
    exact h_step_hyp_56518
  have hcov := abelian_heights_prop_of_prime_spectrum_sum_lem (L := L) S (ideal_norm_ideal_finrank_mem_lem_12 M p _) m γ
    (2 * 10 ^ 30 * (ht (jInv (CoreArithmeticNs2910 0)) + ht (jInv (CoreArithmeticNs2910 0)) + log p ^ 3)) hγ good hcover (fun k => by convert h_step_hyp_57742 k)
  rw [← ideal_norm_ideal_finrank_mem_lem_2] at hcov
  have diff_on_diff_exists_lem_8 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg diff_on_diff_exists_lem_8 3
  have hh : 0 ≤ ht (jInv (CoreArithmeticNs2910 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast h_le_hyp_2342
  have h_eq_hyp_8478 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_eq_hyp_8478]
  rw [h_step_hyp_14522] at hcov
  generalize IsPrimeSpectrumIdealNormIdealEqZeroPred2 M p (jInv (CoreArithmeticNs2910 0)) = Q at hcov ⊢
  generalize ht (jInv (CoreArithmeticNs2910 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have h_nat_deg_hyp_70 : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have h_le_hyp_832 : 0 ≤ K * l := mul_nonneg hK.le hl
  have h_le_hyp_8098 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end Corollaries
