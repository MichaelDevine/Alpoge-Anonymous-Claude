module
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsNePart3
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumDiscrPart2
public import Proofs.CoreArithmetic.CorollariesLogLe1584
public import Proofs.ArtinGalois.CorollariesIdealNormIdealPart2
public import Proofs.ArtinGalois.CorollariesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.CorollariesArtinGaloisGaloisPart2
public import Proofs.AbelianHeights.CorollariesMatrixNeZero
public import Proofs.AbelianHeights.CorollariesAbelianHeights182
public import Proofs.AbelianHeights.CorollariesAbelianHeights120
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma prime_spectrum_ideal_eq_lem_4 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot Q⟩, hQq.over.symm⟩

private lemma prime_spectrum_eq_zero_of_log_lem {K : Type} [Field K] [NumberField K] (j : K) :
    ∃ u u' : K, u ≠ 0 ∧ u' ≠ 0 ∧ ht u + ht u' ≤ 2 * ht j + Real.log 3456 ∧
      ∀ q : HeightOneSpectrum (𝓞 K), valPrimeSpectrumDef_6 q u = 0 → valPrimeSpectrumDef_6 q u' = 0 →
        j = 0 ∨ j = 1728 ∨ (valPrimeSpectrumDef_6 q j = 0 ∧ valPrimeSpectrumDef_6 q (j - 1728) = 0) := by
  by_cases hj : j = 0 ∨ j = 1728
  · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, fun _ _ _ => hj.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    have h₁ := log_height_le_lem_88 j
    have h₂ : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    rw [log_height_log_eq_zero_lem_2, add_zero]
    linarith
  · push Not at hj
    refine ⟨j, j - 1728, hj.1, sub_ne_zero.mpr hj.2, ?_, fun q h₁ h₂ => Or.inr (Or.inr ⟨h₁, h₂⟩)⟩
    linarith [log_le_lem_1584 j]

theorem abelian_heights_prop_lem_314 (hT : AbelianHeightsStruct128) (h_step_hyp_29500 : WittSubspaceFactorsNs) (h_step_hyp_56518 : PrimeSpectrumIdealNormIdealStruct22)
    (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) (hL : SchemesCurvesNs854) : DiscrFinrankPrimeStruct6 := by
  classical
  intro F _ _ W₁ W₂ p h hΔ₁ h_ne_zero_hyp_408 h_step_hyp_12358 hp hc hh
  have : Fact p.Prime := ⟨hp⟩
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD : 1 ≤ (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have h_discr_abs_le_hyp_4 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := hh ▸ add_nonneg (log_height_le_lem_88 _) (log_height_le_lem_88 _)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
  obtain ⟨u₁, u₁', hu₁, h_step_hyp_13002, h_surj_hyp_44, h_step_hyp_38806⟩ := prime_spectrum_eq_zero_of_log_lem (jInv W₁)
  obtain ⟨tensorLiouvilleDef_56, u₂', hu₂, h_ideal_hyp_40, h_surj_hyp, h_step_hyp_10760⟩ := prime_spectrum_eq_zero_of_log_lem (jInv W₂)
  have hx : ∀ k, (![u₁, u₁', tensorLiouvilleDef_56, u₂'] : Fin 4 → F) k ≠ 0 := by
    intro k; fin_cases k <;> assumption
  have hsum : ∑ k, ht ((![u₁, u₁', tensorLiouvilleDef_56, u₂'] : Fin 4 → F) k) ≤ 4 * h + 4 * Real.log 3456 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith
  rcases prime_spectrum_discr_exists_of_log_prime_lem_2 h_eq_hyp_2758 _ hx h infPlaceFinPlaceDiscrDef hsum p hp with h_step_hyp_26826 |
    ⟨h_le_hyp_14906, l, q, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_244, h_log_le_hyp_1098, h_log_le_hyp_540, hq, h_step_hyp_30152⟩
  · exact h_step_hyp_26826
  obtain ⟨σ₀⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_prod_ne_zero_hyp_6, val_fld_3716, -, -, -, he, hτ, -, hlift⟩ :=
    h_step_hyp_29500 F W₁ W₂ σ₀ p hΔ₁ h_ne_zero_hyp_408 h_le_hyp_14906
  subst h_prod_ne_zero_hyp_6 val_fld_3716
  have hΔ : ∀ i, (W i).Δ ≠ 0 := by
    intro i; fin_cases i; exacts [hΔ₁, h_ne_zero_hyp_408]
  have h_log_le_hyp_236 : l % 3 = 1 := by omega
  have h_lt_hyp_74 : l % 4 = 1 := by omega
  have hj : ∀ i, (jInv (W i) = 0 ∧ l % 3 = 1) ∨ (jInv (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W i) ≠ 0 ∧ jInv (W i) ≠ 1728 ∧ valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧
        valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0) := by
    intro i
    have key : jInv (W i) = 0 ∨ jInv (W i) = 1728 ∨
        (valPrimeSpectrumDef_6 q (jInv (W i)) = 0 ∧ valPrimeSpectrumDef_6 q (jInv (W i) - 1728) = 0) := by
      fin_cases i
      exacts [h_step_hyp_38806 q (h_step_hyp_30152 0) (h_step_hyp_30152 1), h_step_hyp_10760 q (h_step_hyp_30152 2) (h_step_hyp_30152 3)]
    by_cases h0 : jInv (W i) = 0
    · exact Or.inl ⟨h0, h_log_le_hyp_236⟩
    by_cases h1 : jInv (W i) = 1728
    · exact Or.inr (Or.inl ⟨h1, h_lt_hyp_74⟩)
    rcases key with h_deriv_hyp_28 | h_eq_hyp_8490 | hu
    exacts [absurd h_deriv_hyp_28 h0, absurd h_eq_hyp_8490 h1, Or.inr (Or.inr ⟨h0, h1, hu⟩)]
  obtain ⟨ρ₀, h_le_hyp_2296⟩ := zmod_prop_of_prime_inj_lem (L := L) (W 0) p (e 0) (he 0)
  obtain ⟨ρ₁, h_le_hyp_12318⟩ := zmod_prop_of_prime_inj_lem (L := L) (W 1) p (e 1) (he 1)
  obtain ⟨ψ, h_step_hyp_53668, hψ⟩ := artin_galois_prop_of_galois_prime_lem_10 (W 0) (W 1) hΔ₁ h_ne_zero_hyp_408 p (e 0) (e 1)
    (he 0) (he 1) ρ₀ ρ₁ h_le_hyp_2296 h_le_hyp_12318 hc
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p ψ.det h_le_hyp_14906 h_step_hyp_53668
  obtain ⟨ρ, h_ne_zero_hyp_548, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_le_hyp_13046, h_step_hyp_15398, -⟩ := hτ 0
  obtain ⟨Λ₁, h_step_hyp_27026, hτ₁, -⟩ := hτ 1
  have h_step_hyp_14068 : R ψ (τ 0) (τ 1) ≠ 0 := hR.ne_zero ψ (τ 0) (τ 1) rfl fun X hX _ =>
    absurd hX (abelian_heights_not_of_matrix_lem (h_step_hyp_12358 (ι.comp (algebraMap F L))) Λ₀ Λ₁ h_le_hyp_13046 h_step_hyp_27026 (τ 0) (τ 1) h_step_hyp_15398 hτ₁ X)
  have h_lt_hyp_894 : ρ ≠ 0 := by
    rintro rfl
    exact h_step_hyp_14068 (by rw [← h_ne_zero_hyp_548, map_zero])
  obtain ⟨w₀, hw₀⟩ := prime_spectrum_ideal_eq_lem_4 (L := L) q
  obtain ⟨h_step_hyp_36522, h_le_hyp_18⟩ := artin_galois_prop_of_prime_spectrum_galois_lem_16 q l hl hq w₀ hw₀
  have h_step_hyp_44462 := finrank_prop_of_prime_spectrum_galois_lem q l hl hq w₀ hw₀ h_step_hyp_36522 h_le_hyp_18 ⊤ 1
    (by rw [Subgroup.index_top]) (fun _ => True) (fun _ _ => trivial)
  have h_eq_hyp_1620 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ : L ≃ₐ[F] L, IsPrimeSpectrumPropPred18 l w σ ∧ True},
      PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ, hσ, -⟩
    have hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[F] L)
        (e i v) = e i (((![(ρ₀ σ : Matrix (Fin 2) (Fin 2) (ZMod p)), (ρ₁ σ : Matrix (Fin 2) (Fin 2) (ZMod p))] :
          Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p)) i).mulVec v) := by
      intro i v; fin_cases i; exacts [h_le_hyp_2296 σ v, h_le_hyp_12318 σ v]
    convert abelian_heights_prop_of_galois_prime_lem_10 hT ι p h_le_hyp_14906 W hΔ e he τ hτ hR ψ rfl h_step_hyp_53668 ρ h_ne_zero_hyp_548 h_lt_hyp_894 l hl h_mem_hyp_1610 combinatorics_graph_ne_zero_lem_98
      h_log_le_hyp_540 q hq hj w hw σ hσ _ hM (Or.inl (hψ σ)) using 1
    ring
  have h_eq_hyp_1326 := artin_galois_prop_of_prime_spectrum_galois_lem_20 h_step_hyp_56518 ρ (algebraMap F L (jInv (W 0))) (algebraMap F L (jInv (W 1))) p N A hp
    hR.pos.1 hR.pole h_lt_hyp_894 hbase ?_ q _ (fun w hw => hw.1) _
    (div_nonneg (Nat.cast_nonneg _) (by norm_num)) h_eq_hyp_1620 1 h_step_hyp_44462
  · rw [witt_subspace_eq_lem_1570, witt_subspace_eq_lem_1570, ← hh, hq] at h_eq_hyp_1326
    rw [h_discr_abs_le_hyp_4] at h_log_le_hyp_1098 ⊢
    refine core_arithmetic_le_lem_5764 _ _ h p l hd hD infPlaceFinPlaceDiscrDef hp.two_le h_mem_hyp_1610 h_log_le_hyp_1098 ?_
    have hX : 0 ≤ h + Real.log p ^ 3 := add_nonneg infPlaceFinPlaceDiscrDef (pow_nonneg (Real.log_natCast_nonneg p) 3)
    have h_step_hyp_19662 : 0 ≤ (finrank ℚ F : ℝ) * (h + Real.log p ^ 3) := mul_nonneg (Nat.cast_nonneg _) hX
    push_cast at h_eq_hyp_1326
    nlinarith
  · intro σ
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_hyp_702⟩ := hconj σ
    rw [h_lt_hyp_702, ← hj₁, ← hj₂]
    exact hR.size ψ' τ₁ τ₂ hψ'

end Corollaries
