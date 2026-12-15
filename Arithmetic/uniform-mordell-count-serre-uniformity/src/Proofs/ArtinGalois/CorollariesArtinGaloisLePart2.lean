module
public import Proofs.AbelianHeights.CorollariesFinrankPrimeStruct24
public import Proofs.AbelianHeights.AbelianHeightsNs426AbelianHeightsLe
public import Proofs.AbelianHeights.AbelianHeightsNs426AbelianHeightsEq
public import Proofs.ArtinGalois.AbelianHeightsNs426AbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLtPart2
public import Proofs.ArtinGalois.MatrixLinearNs12CombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open Corollaries.AbelianHeightsNs426

private theorem artin_galois_le_lem_3466 (p : ℕ) (hp : abelianHeightsDef_344 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ abelianHeightsDef_344 :=
    abelian_heights_le_lem_804 ▸ abelian_heights_le_lem_154 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem artin_galois_prop_of_matrix_prime_lem_2 {F : Type} [Field F] [NumberField F] (h_step_hyp_44922 : PrimeProdZmodStruct)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, schemesCurvesDef_452 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : SchemesCurvesStruct92 W, p • T = 0 →
        schemesCurvesDef_452 W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, h_finite_hyp_216, -, hL⟩ := Arithmetic2.Variants.MatrixLinearNs12.artin_galois_eq_lem_1356 h_step_hyp_44922 F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have det_exists_lem_30 : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have h_eq_hyp_5380 : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [det_exists_lem_30]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, matrix_prime_zmod_exists_lem, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono h_eq_hyp_5380 L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, det_exists_lem_30] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine abelian_heights_mem_of_prime_zmod_lem_8 W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem artin_galois_eq_lem_6350 : IsAbelianHeightsEqPred896 := by
  classical
  intro h_step_hyp_44922 val_fld_256 h_eq_hyp_7178 h_step_hyp_40584 hIn h_step_hyp_58062 hTS hSc h_le_hyp_12420 h_sum_hyp_356 F _ _ W p hΔ hp h_card_hyp_30 hpd h_eq_hyp_6070
  obtain ⟨hL, h_le_hyp_2518⟩ := artin_galois_le_lem_3466 p h_card_hyp_30
  have hh : 0 ≤ ht (jInv W) := by unfold ht; positivity
  have val_fld_5668 : 1 ≤ log p := by linarith
  have val_fld_4420 : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ val_fld_5668 (by norm_num)
  have h_finrank_le_hyp_46 : log p ≤ log p ^ 3 := le_self_pow₀ val_fld_5668 (by norm_num)
  have h_coeff_eq_hyp_6 : 1 ≤ log p ^ 3 := one_le_pow₀ val_fld_5668
  have val_fld_1586 : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_not_hyp_156 : 2 / ((p : ℝ) + 1) * ht (jInv W) ≤ 1 / 1000 * ht (jInv W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have h_step_hyp_37208 : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_hyp_1096 : 1 / (p : ℝ) * ht (jInv W) ≤ 1 / 1000 * ht (jInv W) :=
    mul_le_mul_of_nonneg_right h_step_hyp_37208 hh
  have prop_fld_1748 : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have h_step_hyp_59630 := h_sum_hyp_356 F W p hΔ hp h_card_hyp_30 hpd h_eq_hyp_6070
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ val_fld_5668 (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (abelian_heights_le_lem_1086 W p hΔ h_le_hyp_2518 hc)
  push Not at hc
  obtain ⟨h_eq_hyp_1426, h_step_hyp_53056⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := h_step_hyp_44922 F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := abelian_heights_eq_lem_2798 F W p e he
  set G := r.range with h_step_hyp_17858
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, schemesCurvesDef_452 W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, schemesCurvesDef_452 W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨h_step_hyp_21986, h_step_hyp_58500, h_step_hyp_27464⟩ := h_step_hyp_58062 F W p hΔ h_eq_hyp_1426 h_step_hyp_53056 hp prop_fld_1748
  have theta : (ht (jInv W) ≤ log p ^ 21 ∨ PrimeSpectrumNormStruct W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (jInv W) ≤ log p ^ 3 ∨
        abelianHeightsDef_304 W p 3 ≤ 59 * (ht (jInv W) / 5000 + log p ^ 3)) →
      ht (jInv W) ≤ log p ^ 21 ∨
        logarithmicRadical (jInv W / 1728) ≤ 47 / 48 * ht (jInv W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases h_step_hyp_19664 : p % 3 = 2
      · simp only [h_step_hyp_19664, ↓reduceIte] at h1
        have := h_step_hyp_58500 h1
        right; linarith
      · simp only [h_step_hyp_19664, ↓reduceIte] at h1
        rcases h3 (hp3 h_step_hyp_19664) with h4 | h4
        · exact Or.inl (h4.trans val_fld_4420)
        · have := h_step_hyp_27464 h1
          right; linarith
  by_cases log_height_le_lem_26 : p ∣ Nat.card G
  · rcases val_fld_256 p G log_height_le_lem_26 with ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ | val_fld_5846
    · obtain ⟨h_coeff_sum_eq_hyp, hTs⟩ := abelian_heights_mem_of_matrix_prime_lem W p e he G hG v abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (jInv W) ≤ log p ^ 3 ∨
          abelianHeightsDef_304 W p k ≤ ((({e v} : Finset (SchemesCurvesStruct92 W)).card : ℕ) : ℝ) *
            (ht (jInv W) / 5000 + log p ^ 3) := fun k hk =>
        artin_galois_prop_of_prime_lem_40 h_step_hyp_44922 h_step_hyp_40584 hIn W p k {e v} hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h_card_hyp_30 hk (by simp [h_coeff_sum_eq_hyp])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans val_fld_4420)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans val_fld_4420)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply h_eq_hyp_6070
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (val_fld_5846 g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases h_eq_hyp_7178 p G prop_fld_1748 log_height_le_lem_26 with ⟨J, hJt, h_disjoint_hyp_26, matrix_eq_zero_lem_168⟩ | ⟨hidx, -⟩
    · by_cases mvpoly_poly_submodule_exists_lem_6 : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := mvpoly_poly_submodule_exists_lem_6
        obtain ⟨T, h_coeff_sum_eq_hyp, val_fld_5822, h_prime_mem_hyp_6, val_fld_5644⟩ := abelian_heights_eq_of_matrix_det_lem W p prop_fld_1748 e he G hG J hJt h_disjoint_hyp_26 matrix_eq_zero_lem_168 a ha
        refine theta (hTS F W p T hΔ hp h_card_hyp_30 (by omega) h_coeff_sum_eq_hyp val_fld_5822 h_prime_mem_hyp_6) fun _ => ?_
        rcases artin_galois_prop_of_prime_lem_40 h_step_hyp_44922 h_step_hyp_40584 hIn W p 3 {T 0} hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h_card_hyp_30 (Or.inr rfl)
          (by simp [h_coeff_sum_eq_hyp]) (fun τ h3 _ => ⟨T 0, by simp, val_fld_5644 τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at mvpoly_poly_submodule_exists_lem_6
        rcases h_le_hyp_12420 F W p hΔ hp h_card_hyp_30 (by omega) (abelian_heights_prop_of_matrix_det_lem_2 W p e he G hG J hJt matrix_eq_zero_lem_168 mvpoly_poly_submodule_exists_lem_6)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (jInv W) =
              23 / 24 * ht (jInv W) + 1 / p * ht (jInv W) := by ring
          right; linarith
    · exfalso
      have h_le_hyp_4054 : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, h_finite_hyp_120, h_le_hyp_3342, hKs⟩ := artin_galois_prop_of_matrix_prime_lem_2 h_step_hyp_44922 W p hΔ (by omega) e he r hr h_le_hyp_4054
      have h_le_hyp_12504 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have h_nat_deg_eq_hyp_32 := hSc F W p K hΔ hp h_le_hyp_12504 h_finite_hyp_120 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h_le_hyp_3342)
      omega

end Corollaries
