module
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsNePart3
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumDiscr
public import Proofs.CoreArithmetic.CorollariesLogLe1584
public import Proofs.ArtinGalois.CorollariesIdealNormIdealPart2
public import Proofs.ArtinGalois.CorollariesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.CorollariesAbelianHeightsZmod
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart50
public import Proofs.AbelianHeights.CorollariesAbelianHeights182
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart33
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart7
public import Proofs.AbelianHeights.CorollariesAbelianHeights120
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma prime_spectrum_ideal_eq_lem_4 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma abelian_heights_ne_zero_lem_214 (hT : AbelianHeightsStruct128) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : IsAbelianHeightsEqPred336 (W.map σ) Λ) (τ : ℍ) (h_step_hyp_29034 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (h_step_hyp_14368 : ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 τ).lattice, α * ω ∈ (abelianHeightsDef_192 τ).lattice) → ∃ n : ℤ, α = n) :
    jInv W ≠ 0 ∧ jInv W ≠ 1728 := by
  have h_step_hyp_55418 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have matrix_eq_zero_lem_168 := abelian_heights_eq_lem_1470 hT.zmodDef_170 _ h_step_hyp_55418 Λ hΛ τ h_step_hyp_29034
  have mvpoly_poly_coeff_eq_lem_106 : jInv (W.map σ) = σ (jInv W) := by
    simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have matrix_linear_le_lem_662 : discrMatrixDef τ = 0 ∨ discrMatrixDef τ = 1728 := by
    rw [matrix_eq_zero_lem_168, mvpoly_poly_coeff_eq_lem_106]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, h_le_hyp_7408⟩ := matrix_linear_ne_lem_134 hT.card_prod_le_lem_2 hT.zmodDef_170 τ matrix_linear_le_lem_662
  obtain ⟨n, hn⟩ := h_step_hyp_14368 α hα
  exact h_le_hyp_7408 n hn

theorem abelian_heights_prop_lem_232 (hT : AbelianHeightsStruct128) (h_step_hyp_29500 : WittSubspaceFactorsNs) (h_step_hyp_56518 : PrimeSpectrumIdealNormIdealStruct22)
    (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) (hD : IsMatrixPrimeCardExistsPred2) (h_step_hyp_44922 : PrimeProdZmodStruct)
    (hL : SchemesCurvesNs854) : DiscrFinrankPrimeStruct2 := by
  intro F _ _ W σ p hΔ h_step_hyp_39844 hp h_eq_hyp_6070
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (jInv W) := log_height_le_lem_88 _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have h_discr_abs_le_hyp_4 : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h_discr_abs_le_hyp_4]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact core_arithmetic_le_lem_144 _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, h_prod_ne_zero_hyp_6, val_fld_3716, -, h_step_hyp_3464, h_step_hyp_50286, he, hτ, -, hlift⟩ :=
    h_step_hyp_29500 F W W σ p hΔ hΔ hp1
  obtain ⟨h_step_hyp_31050, h_ne_zero_hyp_1472⟩ := h_step_hyp_50286 rfl
  subst h_step_hyp_3464
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [h_prod_ne_zero_hyp_6, val_fld_3716]
  have h_ne_zero_hyp_420 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, h_step_hyp_29034, -⟩ := hτ 0
  rw [h_prod_ne_zero_hyp_6] at hΛ
  have h_step_hyp_14368 : ∀ α : ℂ, (∀ ω ∈ (abelianHeightsDef_192 (τ 0)).lattice, α * ω ∈ (abelianHeightsDef_192 (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => abelian_heights_eq_lem_1298 h_step_hyp_39844 Λ hΛ (τ 0) h_step_hyp_29034 α hα
  have hj := abelian_heights_ne_zero_lem_214 hT hΔ _ Λ hΛ (τ 0) h_step_hyp_29034 h_step_hyp_14368
  have hx : ∀ k, (![jInv W, jInv W - 1728, jInv W, jInv W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![jInv W, jInv W - 1728, jInv W, jInv W - 1728] : Fin 4 → F) k) ≤
      4 * ht (jInv W) + 4 * Real.log 3456 := by
    have h1 := log_le_lem_1584 (jInv W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases prime_spectrum_discr_exists_of_log_prime_lem h_eq_hyp_2758 _ hx (ht (jInv W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_1098, h_log_le_hyp_540, hq, polynomial_rings_eq_lem_1442⟩
  · rwa [h_discr_abs_le_hyp_4] at hfin
  rw [h_discr_abs_le_hyp_4] at h_log_le_hyp_1098
  have h_ne_zero_hyp_424 : valPrimeSpectrumDef_6 q (jInv W) = 0 := by simpa using polynomial_rings_eq_lem_1442 0
  have h_ne_zero_hyp_282 : valPrimeSpectrumDef_6 q (jInv W - 1728) = 0 := by simpa using polynomial_rings_eq_lem_1442 1
  have h_le_hyp_6852 : ∀ i, (jInv (W' i) = 0 ∧ l % 3 = 1) ∨ (jInv (W' i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W' i) ≠ 0 ∧ jInv (W' i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W' i)) = 0 ∧
        valPrimeSpectrumDef_6 q (jInv (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, h_ne_zero_hyp_424, h_ne_zero_hyp_282⟩)
  choose mvpoly_poly_fld_6 h_le_hyp_10892 using fun i => zmod_prop_of_prime_inj_lem (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := prime_spectrum_ideal_eq_lem_4 (L := L) q
  obtain ⟨σ₀, h_step_hyp_41162⟩ := artin_galois_prop_of_prime_spectrum_galois_lem_16 q l hl hq w₀ hw₀
  have hr₀ := abelian_heights_prop_of_galois_prime_lem_18 hT ι p hp1 (W' 0) (h_ne_zero_hyp_420 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_540 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, h_ne_zero_hyp_424, h_ne_zero_hyp_282⟩) w₀ hw₀ σ₀ h_step_hyp_41162 _ (h_le_hyp_10892 0 σ₀)
  have hG := artin_galois_prop_of_galois_prime_lem_8 h_step_hyp_44922 (W' 0) (h_ne_zero_hyp_420 0) p (by omega) (e 0) (he 0)
    (mvpoly_poly_fld_6 0) (h_le_hyp_10892 0) (by rw [hW' 0]; exact h_eq_hyp_6070)
  obtain ⟨a, J, H, h_lt_hyp_1466, h_step_hyp_62786, ha, diff_det_eq_of_matrix_lem_6, -, h_step_hyp_10504, hH⟩ :=
    zmod_prop_of_matrix_det_lem_4 hD (by omega) (mvpoly_poly_fld_6 0).range hG (mvpoly_poly_fld_6 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 diff_det_eq_of_matrix_lem_6
  obtain ⟨ρ, h_ne_zero_hyp_548, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have h_lt_hyp_894 : ρ ≠ 0 := by
    intro h0
    apply ConvexMeasureNs256.core_arithmetic_prop_of_matrix_det_lem_4 hR (by omega) ha0 h_step_hyp_62786 h_lt_hyp_1466 rfl h_step_hyp_14368
    have h := h_ne_zero_hyp_548
    rw [← h_step_hyp_31050, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (mvpoly_poly_fld_6 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact h_step_hyp_10504
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((mvpoly_poly_fld_6 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((mvpoly_poly_fld_6 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (mvpoly_poly_fld_6 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have h_step_hyp_44462 := finrank_prop_of_prime_spectrum_galois_lem q l hl hq w₀ hw₀ σ₀ h_step_hyp_41162 (H.comap (mvpoly_poly_fld_6 0)) 60 hidx P hP
  have h_eq_hyp_1620 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', IsPrimeSpectrumPropPred18 l w σ' ∧ P σ'},
      PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv W)) (algebraMap F L (jInv W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := abelian_heights_prop_of_galois_prime_lem_10 hT ι p hp1 W' h_ne_zero_hyp_420 e he τ hτ hR (a • 1 + J) rfl diff_det_eq_of_matrix_lem_6 ρ h_ne_zero_hyp_548
      h_lt_hyp_894 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98 h_log_le_hyp_540 q hq h_le_hyp_6852 w hw σ' hσ'
      (fun i => ((mvpoly_poly_fld_6 i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => h_le_hyp_10892 i σ' v)
      (Or.inr ⟨h_prod_ne_zero_hyp_6.trans val_fld_3716.symm, h_step_hyp_31050, h_ne_zero_hyp_1472, a, c, J, rfl, h_step_hyp_62786, h_lt_hyp_1466, hc⟩)
    rw [h_prod_ne_zero_hyp_6, val_fld_3716] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (jInv W))‖ +
      log⁺ ‖σ' (algebraMap F L (jInv W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_hyp_702⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← h_lt_hyp_702] at key
  have h_eq_hyp_1326 := artin_galois_prop_of_prime_spectrum_galois_lem_20 h_step_hyp_56518 ρ _ _ p N A hp hR.pos.1 hR.pole h_lt_hyp_894 hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) h_eq_hyp_1620 60 h_step_hyp_44462
  rw [witt_subspace_eq_lem_1570, hq] at h_eq_hyp_1326
  refine core_arithmetic_le_lem_5764 _ _ _ p l hd hD1 hh hp.two_le h_mem_hyp_1610 h_log_le_hyp_1098 ?_
  have val_fld_4420 : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have h_step_hyp_60666 : 0 ≤ (finrank ℚ F : ℝ) * ht (jInv W) := mul_nonneg (Nat.cast_nonneg _) hh
  have h_finrank_le_hyp_120 : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) val_fld_4420
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at h_eq_hyp_1326 ⊢
  push_cast at h_eq_hyp_1326
  nlinarith

end Corollaries
