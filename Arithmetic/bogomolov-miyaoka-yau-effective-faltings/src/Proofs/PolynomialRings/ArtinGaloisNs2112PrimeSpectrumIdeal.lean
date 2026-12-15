import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs2006

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem prime_spectrum_ideal_prop_lem {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem val_iff_lem_120 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, val_iff_lem_336, val_iff_lem_336]

theorem deriv_eq_lem_320 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    matrixDetDerivDef D u = (∏ i, (u i)⁻¹) * mvpolyPolyMvpolyDef D u := by
  unfold matrixDetDerivDef mvpolyPolyMvpolyDef
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem polynomial_rings_eq_lem_2770 {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • wedgeD L p τ : PluriForm L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => wedgeD L p τ : PluriForm L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => wedgeD L p τ)]
  simp [Finset.prod_const]

theorem abelian_heights_le_lem_476 {E : IntermediateField L K} (X : ArtinGaloisNs80 L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, PolynomialRingsTransportNs2 X O → ArtinGaloisNs2368 E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / artinGaloisDef_496 X μ E D ≤ m := by
  have hle : (m : ENNReal) / artinGaloisDef_496 X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold artinGaloisDef_496
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / artinGaloisDef_496 X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem polynomial_rings_le_of_val_lem (h_step_hyp_53560 : ArtinGaloisCoreNs) (X : ArtinGaloisNs80 L K) (Δ : PolynomialRingsNs1372 X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : PolynomialRingsTransportNs2 X O) (π : K) (hπ : ArtinGaloisNs2620 O π)
    (h_step_hyp_11082 : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (h_mem_hyp_4208 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * IsValExistsPred4 Δ O) ≤ n' := by
  have h_step_hyp_24042 : Δ.level ≠ 0 := Δ.witt_subspace_le_lem_176.ne'
  obtain ⟨-, π₀, hπ₀⟩ := h_step_hyp_53560 L K X O hP
  have h_le_hyp_8336 : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have h_coeff_hyp_50 : O.valuation π₀ < 1 := hπ₀.1.val_lt_of_irred_lem
  rw [hπ.eq hπ₀.1] at h_step_hyp_11082
  have h_lt_hyp_92 : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.witt_subspace_le_lem_176
  have matrix_linear_eq_lem_5150 : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ h_le_hyp_8336 h_coeff_hyp_50).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [h_step_hyp_11082, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨combinatoricsGraphDef_306, h_step_hyp_38906, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow h_step_hyp_24042)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have core_arithmetic_eq_lem_1284 := matrix_linear_eq_lem_5150 t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_mem_hyp_4208
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_le_hyp_8336 h_coeff_hyp_50).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * IsValExistsPred4 Δ O) := by
        gcongr
        unfold IsValExistsPred4
        exact le_sup_left
  · have h_step_hyp_6248 : (Δ.level : ENNReal) / Δ.weight combinatoricsGraphDef_306 ≤ IsValExistsPred4 Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := h_step_hyp_38906
      unfold IsValExistsPred4
      refine le_sup_of_le_right (le_iSup₂_of_le combinatoricsGraphDef_306 ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold mvpolyPolyDef_636
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn combinatoricsGraphDef_306 l') / X.x b ^ Δ.deg combinatoricsGraphDef_306)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn combinatoricsGraphDef_306 l')) *
              (O.valuation (X.x b ^ Δ.deg combinatoricsGraphDef_306))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn combinatoricsGraphDef_306 l)) *
              (O.valuation (X.x b ^ Δ.deg combinatoricsGraphDef_306))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight combinatoricsGraphDef_306 = 0
    · have htop : IsValExistsPred4 Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h_step_hyp_24042)] at h_step_hyp_6248
        exact top_le_iff.1 h_step_hyp_6248
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have core_arithmetic_eq_lem_1284 := matrix_linear_eq_lem_5150 t ht
    have e2 : O.valuation (x ^ Δ.weight combinatoricsGraphDef_306) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight combinatoricsGraphDef_306 * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_mem_hyp_4208
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_le_hyp_8336 h_coeff_hyp_50).1 h0
    push_cast at h
    have hmw : m * Δ.weight combinatoricsGraphDef_306 ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight combinatoricsGraphDef_306 ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight combinatoricsGraphDef_306 * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight combinatoricsGraphDef_306 : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight combinatoricsGraphDef_306)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * IsValExistsPred4 Δ O) := by gcongr

theorem sum_eq_lem_20 [CharZero L] (h_step_hyp_53560 : ArtinGaloisCoreNs) (h_step_hyp_44430 : Chain2) (hLog : IsMvpolyPolyEqPred96) (X : ArtinGaloisNs80 L K)
    (Δ : PolynomialRingsNs1372 X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (PolynomialRingsNs448 : Fin p → Derivation L K K) (h_step_hyp_12012 : ∀ a i, PolynomialRingsNs448 a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : IsValExistsPred2 (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      matrixDetDerivDef PolynomialRingsNs448 w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / matrixDetDerivDef PolynomialRingsNs448 w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.MvpolyPolyStruct58 O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, IsRegularOn L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • power_2 L m τ (f i)) ∧
      ∀ e, PolynomialRingsTransportNs2 X O → ArtinGaloisNs2368 E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * IsValExistsPred4 Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with h_step_hyp_33764
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      IsRegularOn L p m (D : Set E) (u ^ (m - k) • power_2 L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold power_2 at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, h_mem_hyp_1828, h_step_hyp_5298, hy0, hg, h_mem_hyp_3830⟩ := hO
  have h_val_hyp_36 : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (h_mem_hyp_1828 a)
  let h_prime_spectrum_hyp_2 : Fin p → E := fun a => ⟨w a, h_val_hyp_36 a⟩
  obtain ⟨j, h_exists_hyp_166, h_step_hyp_22058⟩ := h_step_hyp_44430 L K E p τ h_prime_spectrum_hyp_2 hτ
  have h_le_hyp_2224 : mvpolyPolyMvpolyDef PolynomialRingsNs448 (fun a => (τ a : K)) = 1 := by
    unfold mvpolyPolyMvpolyDef
    have h : (Matrix.of fun a b => PolynomialRingsNs448 a (τ b : K)) = 1 := by
      ext a b
      simp [h_step_hyp_12012, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have matrix_eq_zero_lem_168 : matrixDetDerivDef PolynomialRingsNs448 w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := h_step_hyp_22058 PolynomialRingsNs448
    rw [h_le_hyp_2224, mul_one] at h
    rw [deriv_eq_lem_320, ← h]
  have h_prod_ne_zero_hyp : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [matrix_eq_zero_lem_168] at h_step_hyp_5298
    exact mul_ne_zero_iff.1 h_step_hyp_5298
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 h_prod_ne_zero_hyp.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have h_ne_zero_hyp_2078 : ∀ a, h_prime_spectrum_hyp_2 a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [h_prime_spectrum_hyp_2] using h')
  have hj0 : j ≠ 0 := fun h => h_prod_ne_zero_hyp.2 (by simp [h])
  have h_step_hyp_42942 : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have h_prod_ne_zero_hyp_14 : (∏ a, h_prime_spectrum_hyp_2 a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => h_ne_zero_hyp_2078 a
  set g : E := f i * (∏ a, h_prime_spectrum_hyp_2 a) ^ m / j ^ m with h_step_hyp_44526
  have hcoe : (((∏ a, h_prime_spectrum_hyp_2 a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have h_step_hyp_21130 : ((g : E) : K) = (f i : K) / matrixDetDerivDef PolynomialRingsNs448 w ^ m := by
    rw [matrix_eq_zero_lem_168, Finset.prod_inv_distrib, h_step_hyp_44526, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have h_step_hyp_45132 : (j : K) ≠ 0 := h_prod_ne_zero_hyp.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : power_2 L m τ (f i) = power_2 L m h_prime_spectrum_hyp_2 (g / (∏ a, h_prime_spectrum_hyp_2 a) ^ m) := by
    unfold power_2
    rw [h_exists_hyp_166, polynomial_rings_eq_lem_2770, smul_smul]
    congr 1
    rw [h_step_hyp_44526]
    field_simp
  have abs_sum_le_lem_246 : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have h_mem_hyp_4208 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← h_step_hyp_21130, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (abs_sum_le_lem_246 hy0)))).1 h
  have h_step_hyp_24042 : Δ.level ≠ 0 := Δ.witt_subspace_le_lem_176.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases h_mem_hyp_3830 with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨combinatoricsGraphDef_306, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff h_step_hyp_24042).1 (h_mem_hyp_4208.trans (pow_le_one' hy1 m))
  have h_mem_hyp_16 : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have artin_galois_exists_lem_376 : ∀ e, PolynomialRingsTransportNs2 X O → ArtinGaloisNs2368 E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * IsValExistsPred4 Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * IsValExistsPred4 Δ O :=
      one_le_mul (by exact_mod_cast he.nat_deg_exists_lem_2) (by unfold IsValExistsPred4; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * IsValExistsPred4 Δ O) := mul_le_mul_right h1 _
  rcases h_mem_hyp_3830 with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have h_val_hyp_152 : O.valuation (algebraMap E K (∏ a, h_prime_spectrum_hyp_2 a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, artin_galois_exists_lem_376⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, h_prime_spectrum_hyp_2 a) ^ m, fun _ _ => h_prime_spectrum_hyp_2, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, h_val_hyp_152, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [power_2]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, artin_galois_exists_lem_376⟩
      rw [hη]
      exact hR1 h_prime_spectrum_hyp_2 g m h_ne_zero_hyp_2078 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.val_lt_of_irred_lem
    have h_lt_hyp_156 : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have core_arithmetic_le_lem_1142 : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ h_lt_hyp_156 hu1).1 (hn ▸ h_mem_hyp_16)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le core_arithmetic_le_lem_1142
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 h_prime_spectrum_hyp_2 g _ h_ne_zero_hyp_2078 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have h_lt_hyp_1526 := artin_galois_exists_lem_376 e hP he
    have he0 := he.nat_deg_exists_lem_2
    obtain ⟨-, π, u', hπ, hu', h_eq_hyp_7886⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (val_iff_lem_120 _ O g (u' ^ n')).1 (by rw [← h_step_hyp_33764, hn, map_pow, hu.1.eq hu'])
    have h_step_hyp_11082 : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [h_eq_hyp_7886, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact h_lt_hyp_1526
    · rw [min_eq_right h]
      exact polynomial_rings_le_of_val_lem h_step_hyp_53560 X Δ O m e n' (g : K) y x hP π hπ h_step_hyp_11082 he0 hy0 h_mem_hyp_4208 hx1 hyx

end PolynomialRingsNs2006

open PolynomialRingsNs2006 in
theorem PolynomialRingsNs2006 : IsArtinGaloisEqPred1778 := by
  intro h_le_hyp_8554 h_step_hyp_53560 h_step_hyp_44430 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨h_le_hyp_1704, u, hu⟩ := h_step_hyp_53560 L E Y D hD
  obtain ⟨hind, -, PolynomialRingsNs448, h_step_hyp_12012, hO⟩ :=
    h_le_hyp_8554 L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have h_step_hyp_17060 : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact h_step_hyp_17060.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have h_eq_hyp_322 : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      IsRegularOn L p m (D : Set E) (u ^ (m - k) • power_2 L m τ (f i)) ∧
      ∀ e, PolynomialRingsTransportNs2 X O → ArtinGaloisNs2368 E O D e →
        (m : ENNReal) / (e * IsValExistsPred4 Δ O) ≤ k := by
    intro O h_mem_hyp_912
    have h_step_hyp_52242 : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := h_le_hyp_1704 a
      rw [← h_mem_hyp_912, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst h_mem_hyp_912
    exact sum_eq_lem_20 h_step_hyp_53560 h_step_hyp_44430 hLog X Δ p m E τ f i hτ PolynomialRingsNs448 h_step_hyp_12012 O u hu (hO O h_step_hyp_52242)
  obtain ⟨h_step_hyp_54108, h_le_hyp_7466⟩ := prime_spectrum_ideal_prop_lem D
  have hex : ∃ a, IsRegularOn L p m (D : Set E) (u ^ a • power_2 L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := h_eq_hyp_322 h_step_hyp_54108 h_le_hyp_7466
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, PolynomialRingsTransportNs2 X O → ArtinGaloisNs2368 E O D e →
        (m : ENNReal) / (e * IsValExistsPred4 Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, artin_galois_eq_lem_8704, hk, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h_eq_hyp_322 O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, supp_coeff_le_of_mvpoly_poly_lem_80⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound h_step_hyp_54108 h_le_hyp_7466
  refine ⟨u, Nat.find hex, hu.1, abelian_heights_le_lem_476 X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hbound O he.1
  exact (supp_coeff_le_of_mvpoly_poly_lem_80 e hP he).trans (Nat.cast_le.2 (by omega))

end Arithmetic2.ArtinGaloisNs2112
