module
public import Proofs.AbelianHeights.CorollariesAbelianHeights486

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

private lemma abelian_heights_eq_lem_1762 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (abelianHeightsDef_358 j₀ t).map f = abelianHeightsDef_358 j₀ (f t) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma abelian_heights_eq_lem_62 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : twoCubic (W.map f) (f x) = f (twoCubic W x) := by
  simp [twoCubic, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma sum_prod_mem_lem_226 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    abelianHeightsDef_226 W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic W (xs k)) ^ 2 := by
  unfold abelianHeightsDef_226 abelianHeightsDef_502
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma abelian_heights_ne_zero_lem_46 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := by
  unfold abelianHeightsDef_358
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma abelian_heights_eq_lem_1196 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (abelianHeightsDef_486 K j₀).toAffine.Point)
    (T₀ : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_mem_hyp_726 : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (matrix_eq_zero_lem_168 : abelianHeightsDef_226 (abelianHeightsDef_486 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = abelianHeightsDef_226 (abelianHeightsDef_358 j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := abelianHeightsDef_358 j₀ (X : K⟦X⟧)
  have hE : abelianHeightsDef_486 K j₀ = W₀.map ψ := by
    rw [abelian_heights_eq_lem_1762, HahnSeries.ofPowerSeries_X]
  have h_step_hyp_40588 : abelianHeightsDef_358 j₀ (0 : K) = W₀.map constantCoeff := by
    rw [abelian_heights_eq_lem_1762, constantCoeff_X]
  have h_step_hyp_52592 : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← h_step_hyp_40588]; exact abelian_heights_ne_zero_lem_46 K j₀
  have h_ne_zero_hyp_1060 : W₀.Δ ≠ 0 := fun h => h_step_hyp_52592 (by rw [h, map_zero])
  have hc₄ : (abelianHeightsDef_486 K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (abelianHeightsDef_486 K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have h_ne_zero_hyp_388 : (abelianHeightsDef_486 K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (abelianHeightsDef_486 K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, twoCubic (abelianHeightsDef_486 K j₀) (ψ x) = ψ (twoCubic W₀ x) := by
    intro x; rw [hE, abelian_heights_eq_lem_62]
  have h_step_hyp_59930 : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => h_ne_zero_hyp_1060 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := sum_prod_mem_lem_226 (abelianHeightsDef_486 K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact h_step_hyp_59930) hp
  rw [matrix_eq_zero_lem_168, hc₄, hb₂, h_ne_zero_hyp_388, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := sum_prod_mem_lem_226 (abelianHeightsDef_358 j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (h_mem_hyp_726 k hk).symm) (abelian_heights_ne_zero_lem_46 K j₀) hp
  have h_eq_hyp_2172 : (abelianHeightsDef_358 j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [h_step_hyp_40588, map_c₄]
  have h_eq_hyp_2484 : (abelianHeightsDef_358 j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [h_step_hyp_40588, map_b₂]
  have h_eq_hyp_1074 : (abelianHeightsDef_358 j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [h_step_hyp_40588, map_b₄]
  have h_eq_hyp_4958 : (abelianHeightsDef_358 j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [h_step_hyp_40588, map_Δ]
  have h_step_hyp_26396 : ∀ x, twoCubic (abelianHeightsDef_358 j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (twoCubic W₀ x) := by
    intro x; rw [h_step_hyp_40588, abelian_heights_eq_lem_62]
  rw [h_eq_hyp_2172, h_eq_hyp_2484, h_eq_hyp_1074, h_eq_hyp_4958, Finset.prod_congr rfl fun k _ => h_step_hyp_26396 (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p h_step_hyp_52592) (hc.trans hR.symm)

private lemma abelian_heights_ne_zero_lem_332 (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply abelian_heights_ne_zero_lem_46 K j₀
  have e : abelianHeightsDef_358 j₀ (0 : K) = (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [abelian_heights_eq_lem_1762, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma poly_eq_lem_272 (K : Type) [Field K] (j₀ : ℤ) :
    abelianHeightsDef_486 K j₀ = (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [abelian_heights_eq_lem_1762, HahnSeries.ofPowerSeries_X]

private lemma abelian_heights_eq_lem_1882 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).Δ) :
    jInv (abelianHeightsDef_486 K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_358 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => abelian_heights_ne_zero_lem_332 K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold jInv
  rw [poly_eq_lem_272, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma abelian_heights_eq_lem_2472 (K : Type) [Field K] [CharZero K] :
    jInv (abelianHeightsDef_486 K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply abelian_heights_eq_lem_1882
  have core_arithmetic_eq_lem_15176 : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [abelianHeightsDef_358, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * core_arithmetic_eq_lem_15176

private lemma abelian_heights_eq_lem_2330 (K : Type) [Field K] [CharZero K] :
    jInv (abelianHeightsDef_486 K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply abelian_heights_eq_lem_1882
  have core_arithmetic_eq_lem_15176 : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [abelianHeightsDef_358, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * core_arithmetic_eq_lem_15176

private lemma coeff_eq_zero_lem_264 {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (matrix_eq_zero_lem_168 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) matrix_eq_zero_lem_168
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma coeff_eq_lem_594 {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma poly_coeff_eq_lem_2 {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [coeff_eq_lem_594 φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma abelian_heights_eq_zero_lem_26 {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (matrix_eq_zero_lem_168 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have core_arithmetic_eq_lem_15176 : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with h_step_hyp_62168
  have h_le_hyp_11494 : constantCoeff σ = 0 := by simp [σ]
  have h_coeff_hyp_34 : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [h_coeff_hyp_34]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have h_sum_hyp_242 : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [h_step_hyp_62168, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), core_arithmetic_eq_lem_15176, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have h_mem_hyp_3302 : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := coeff_eq_zero_lem_264 J ζ e he j matrix_eq_zero_lem_168 hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, h_mem_hyp_3302, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← h_sum_hyp_242, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h_le_hyp_11494) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' h_le_hyp_11494),
      subst_substInvOfIsUnit_left σ h_le_hyp_11494 hσ1, X_subst, hH]

private lemma poly_eq_lem_28 {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma abelian_heights_ne_lem_10 {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have absDef_164 : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have h_le_hyp_5046 : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [absDef_164, hr, pow_one] at h
    exact h_le_hyp_5046 (by linear_combination hθ - (θ + 2) * h)
  · rw [absDef_164, hr] at h
    exact h_le_hyp_5046 (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma abelian_heights_ne_lem_24 {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem abelian_heights_eq_lem_3222 : IsAbelianHeightsEqPred68 := by
  intro h_step_hyp_32340 h_step_hyp_22306 h_step_hyp_30092 K _ _ p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306
  obtain ⟨T₀, hT₀, hk⟩ := h_step_hyp_32340 K j₀ p T x₁ hp prop_fld_1748 hT h₁
  choose! xs hxs h_mem_hyp_726 using hk
  obtain ⟨J, matrix_eq_zero_lem_168, h_step_hyp_17216⟩ := h_step_hyp_22306 K p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 hπ hT h₁ hₗ h_step_hyp_53306
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have combinatorics_graph_ne_zero_lem_98 : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h_le_hyp_14652 : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have h_step_hyp_26124 : xs (l % p) = h_step_hyp_49506 := by
    apply hinj
    rw [← hxs (l % p) combinatorics_graph_ne_zero_lem_98 (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have h_eq_hyp_7258 : (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) := by
    have e1 := h_mem_hyp_726 1 one_pos hp.one_lt
    have el := h_mem_hyp_726 (l % p) combinatorics_graph_ne_zero_lem_98 (Nat.mod_lt _ hp.pos)
    rw [h_le_hyp_14652, one_smul] at e1
    rw [h_step_hyp_26124, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact h_step_hyp_53306
  have h_lt_hyp_1466 : constantCoeff J = j₀ := by
    rw [abelian_heights_eq_lem_1196 j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => h_mem_hyp_726 k (by
        simp at hk; omega) (by simp at hk; omega)) J matrix_eq_zero_lem_168]
    exact h_step_hyp_30092 K p j₀ a b l θ T₀ hp prop_fld_1748 hπ hT₀ h_eq_hyp_7258
  obtain ⟨c, ζ, e, he, hc, h_step_hyp_61318, hζ, h_step_hyp_32884⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      jInv (abelianHeightsDef_486 K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using h_step_hyp_17216,
        abelian_heights_ne_lem_24, abelian_heights_eq_lem_2472 K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using h_step_hyp_17216,
        abelian_heights_ne_lem_10 θ hθ, abelian_heights_eq_lem_2330 K⟩
  obtain ⟨φ, h_ne_zero_hyp_34, hS, h_step_hyp_32750⟩ := abelian_heights_eq_zero_lem_26 J (j₀ : K) c ζ e he hc h_step_hyp_61318 hζ h_lt_hyp_1466
  refine ⟨φ, h_ne_zero_hyp_34, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := poly_coeff_eq_lem_2 φ _ hS μ
  rw [h_step_hyp_32750] at key
  simp only [map_intCast] at key
  rw [matrix_eq_zero_lem_168, h_step_hyp_32884, poly_eq_lem_28, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end Corollaries
