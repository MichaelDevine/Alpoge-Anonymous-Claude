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
public import Proofs.AbelianHeights.CorollariesMatrixNeZeroPart2
public import Proofs.ArtinGalois.CorollariesHelpersArtinGaloisEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_hyp_25920

variable {p : ℕ} [Fact p.Prime]

lemma matrix_zmod_prop_of_prime_lem {F L : Type} [Field F] [Field L] [Algebra F L]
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

lemma zmod_ne_of_matrix_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

lemma abelian_heights_iff_of_matrix_det_lem {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

lemma zmod_ne_of_matrix_det_lem_4 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end h_step_hyp_25920

section WittSubspaceStruct284

lemma abelian_heights_prop_of_prime_spectrum_lem_58 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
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

end WittSubspaceStruct284

theorem abelian_heights_prop_lem_248 (h_step_hyp_44320 : WittSubspaceFactorsNs) (h_step_hyp_38192 : PrimeSpectrumIdealNormIdealStruct22)
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_34676 : IsPrimeZmodExistsPred10) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    (h_step_hyp_40032 : IsMatrixDetPrimeExistsPred6) (h_step_hyp_11294 : IsMatrixDetPrimeEqZeroPred) : IsAbelianHeightsEqPred654 := by
  intro h_step_hyp_58680 F _ _ W₁ W₂ p M hΔ₁ h_ne_zero_hyp_408 h_ne_zero_hyp_354 hpp h_le_hyp_2166 hM1 hMp h_step_hyp_4916
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_prod_ne_zero_hyp_6, val_fld_3716, hζ, hι, -, hbasis, h_step_hyp_7594, hcyc, hlift⟩ :=
    h_step_hyp_44320 F W₁ W₂ σ₀ p hΔ₁ h_ne_zero_hyp_408 hp
  subst h_prod_ne_zero_hyp_6 val_fld_3716
  let P : ∀ i, IsMvpolyPolyInfPlaceExistsPred4 F L (W i) p ι ζ := fun i =>
    { e := e i, inj_eq_lem_460 := (hbasis i).1, prop_fld_1518 := (hbasis i).2, τ := τ i,
      lattice := h_step_hyp_7594 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, h_ne_zero_hyp_1598, hψ⟩ := matrix_det_ne_zero_of_prime_inj_lem_2 (L := L) h_step_hyp_4916 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := h_step_hyp_58680 p ψ.det hp h_ne_zero_hyp_1598
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_le_hyp_13046, h_step_hyp_15398, -⟩ := h_step_hyp_7594 0
  obtain ⟨Λ₁, h_step_hyp_27026, hτ₁, -⟩ := h_step_hyp_7594 1
  rw [hι] at h_le_hyp_13046 h_step_hyp_27026
  have h_step_hyp_14068 : R ψ (τ 0) (τ 1) ≠ 0 := abelian_heights_ne_zero_of_matrix_det_lem_2 hR ψ rfl (τ 0) (τ 1)
    (abelian_heights_not_of_matrix_lem_2 (W 0) (W 1) σ₀ h_ne_zero_hyp_354 Λ₀ Λ₁ h_le_hyp_13046 h_step_hyp_27026 (τ 0) (τ 1) h_step_hyp_15398 hτ₁)
  have h_lt_hyp_894 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact h_step_hyp_14068 hρ.symm
  have h_eq_hyp_8270 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, AbelianHeightsOrderNs (P i).e σ X := fun i σ =>
    matrix_zmod_prop_of_prime_lem (e i) (hbasis i).1 (hbasis i).2 σ
  have h_le_hyp_3056 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_eq_hyp_1620 : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ primeSpectrumDef_18 M p (jInv (W 0)) (jInv (W 1)),
      IsPrimeSpectrumIdealPrimeSpectrumEqPred w v → PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv (W 0)))
        (algebraMap F L (jInv (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * primeSpectrumIdealPrimeSpectrumDef (F := F) w) := by
    intro w v core_arithmetic_eq_lem_15176 hwv
    obtain ⟨h_le_hyp_9886, h_step_hyp_30262, h_step_hyp_28356, hspec⟩ := core_arithmetic_eq_lem_15176
    rcases lt_or_ge (valPrimeSpectrumDef_6 v (jInv (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (valPrimeSpectrumDef_6 v (jInv (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, h_step_hyp_30152⟩ := abelian_heights_prop_of_prime_lem_50 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
        h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ hp hζ (P 0) hwv h_le_hyp_9886 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_eq_hyp_8270 1 σ
      refine abelian_heights_prop_of_prime_spectrum_lem_58 (abelian_heights_prop_of_prime_lem_18 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
        h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ h_ne_zero_hyp_408 hp hζ (P 0) (P 1) hR ψ rfl h_ne_zero_hyp_1598 ρ hρ h_lt_hyp_894 hwv h_le_hyp_9886 M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, zmod_ne_of_matrix_lem h_step_hyp_30152,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_346 hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, h_step_hyp_30152⟩ := abelian_heights_prop_of_prime_lem_50 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
        h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ₁ hp hζ (P 0) hwv h_le_hyp_9886 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_eq_hyp_8270 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (abelian_heights_iff_of_matrix_det_lem h_ne_zero_hyp_1598
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans h_step_hyp_30152) (abelian_heights_prop_of_prime_spectrum_prime_lem_18 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506
        h_mem_hyp_3164 matrix_eq_zero_lem_168 h_ne_zero_hyp_408 hp hζ (P 1) hwv h_le_hyp_9886 h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, h_step_hyp_30152⟩ := abelian_heights_prop_of_prime_lem_50 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
        h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 h_ne_zero_hyp_408 hp hζ (P 1) hwv h_le_hyp_9886 ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := h_eq_hyp_8270 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (abelian_heights_iff_of_matrix_det_lem h_ne_zero_hyp_1598
        (hψ σ X₁ X₂ hX₁ hX₂))).trans h_step_hyp_30152) (abelian_heights_prop_of_prime_spectrum_prime_lem_18 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506
        h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ₁ hp hζ (P 0) hwv h_le_hyp_9886 h₁ σ X₁ hσ hX₁)
    · have h_eq_hyp_1154 : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w σ ∧
          AbelianHeightsOrderNs (P 0).e σ X₁ ∧ AbelianHeightsOrderNs (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ IsPrimeSpectrumZmodMatrixExistsPred ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_10 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
            h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 hΔ₁ hp hζ (P 0) hwv h_le_hyp_9886 hell
          obtain ⟨X₂, hX₂⟩ := h_eq_hyp_8270 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := abelian_heights_prop_of_prime_spectrum_prime_lem_10 h_mem_hyp_660 h_le_hyp_7008 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306
            h_step_hyp_9506 h_mem_hyp_3164 matrix_eq_zero_lem_168 h_ne_zero_hyp_408 hp hζ (P 1) hwv h_le_hyp_9886 hell
          obtain ⟨X₁, hX₁⟩ := h_eq_hyp_8270 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            zmod_ne_of_matrix_det_lem_4 h_ne_zero_hyp_1598 (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine abelian_heights_prop_of_prime_spectrum_lem_58 (abelian_heights_prop_lem_74 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124
        h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 h_step_hyp_40032 h_step_hyp_11294 hΔ₁ h_ne_zero_hyp_408 h_le_hyp_2166 hζ (P 0) (P 1) hR ψ rfl h_ne_zero_hyp_1598 ρ hρ h_lt_hyp_894 hwv h_le_hyp_9886 h₁ h₂ hspec
        h_eq_hyp_1154 (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (abelian_heights_le_lem_1042 h_le_hyp_2166) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have h_step_hyp_56518 := h_step_hyp_38192 L ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ primeSpectrumDef_18 M p (jInv (W 0)) (jInv (W 1)), IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * primeSpectrumIdealPrimeSpectrumDef (F := F) w else 0)
    hpp hR.pos.1 hR.pole h_lt_hyp_894
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, core_arithmetic_eq_lem_15176, hwv⟩ := hw
        exact h_eq_hyp_1620 w v core_arithmetic_eq_lem_15176 hwv
      · unfold PrimeSpectrumMatrixDetStruct
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_hyp_702⟩ := hconj σ
      rw [h_lt_hyp_702, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [witt_subspace_eq_lem_1716, witt_subspace_eq_lem_1716] at h_step_hyp_56518
  have hcov := abelian_heights_prop_of_prime_spectrum_sum_lem (L := L) (primeSpectrumDef_18 M p (jInv (W 0)) (jInv (W 1)))
    (ideal_norm_ideal_finrank_mem_lem_8 M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert h_step_hyp_56518)
  rw [← ideal_norm_ideal_finrank_mem_lem_10, Nat.cast_one, one_mul] at hcov
  have diff_on_diff_exists_lem_8 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (jInv (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (jInv (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg diff_on_diff_exists_lem_8 3
    linarith
  have h_eq_hyp_8478 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_eq_hyp_8478]
  generalize IsPrimeSpectrumIdealNormIdealEqZeroPred M p (jInv (W 0)) (jInv (W 1)) = Q at hcov ⊢
  generalize ht (jInv (W 0)) + ht (jInv (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end Corollaries
