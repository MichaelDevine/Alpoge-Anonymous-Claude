import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs5995

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_lem_5192 {E : IntermediateField L K} (D : ValuationSubring E) :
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

theorem comap_iff_of_ring_hom_lem_7 {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_iff_of_ring_hom_lem_24, comap_iff_of_ring_hom_lem_24]

theorem aux_sym_3578 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    aux_sym_343 D u = (∏ i, (u i)⁻¹) * aux_sym_14 D u := by
  unfold aux_sym_343 aux_sym_14
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem aux_lem_12471 {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • wedgeD_2 L p τ : PluriFormInternal L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => wedgeD_2 L p τ : PluriFormInternal L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => wedgeD_2 L p τ)]
  simp [Finset.prod_const]

theorem aux_le_lem_4070 {E : IntermediateField L K} (X : AuxNs400 L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, AuxNs4105 X O → AuxNs5204 E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / intermediateFieldEnnrealNnrealDef X μ E D ≤ m := by
  have hle : (m : ENNReal) / intermediateFieldEnnrealNnrealDef X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold intermediateFieldEnnrealNnrealDef
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / intermediateFieldEnnrealNnrealDef X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem ennreal_le_lem_9 (h_step_47409 : AuxNs137) (X : AuxNs400 L K) (Δ : AuxNs4000 X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : AuxNs4105 X O) (π : K) (hπ : AuxNs5700 O π)
    (h_step_9735 : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (h_step_54261 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * ennrealNnrealISupDef Δ O) ≤ n' := by
  have h_step_21305 : Δ.level ≠ 0 := Δ.aux_sym_1705.ne'
  obtain ⟨-, π₀, hπ₀⟩ := h_step_47409 L K X O hP
  have h_step_29846 : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have h_step_33313 : O.valuation π₀ < 1 := hπ₀.1.aux_lem_166
  rw [hπ.eq hπ₀.1] at h_step_9735
  have h_step_2622 : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.aux_sym_1705
  have aux_sym_4200 : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ h_step_29846 h_step_33313).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [h_step_9735, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨aux_sym_4775, h_step_34372, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow h_step_21305)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have aux_sym_799 := aux_sym_4200 t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_step_54261
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_step_29846 h_step_33313).1 h0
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
      _ ≤ n' * (e * ennrealNnrealISupDef Δ O) := by
        gcongr
        unfold ennrealNnrealISupDef
        exact le_sup_left
  · have h_step_5457 : (Δ.level : ENNReal) / Δ.weight aux_sym_4775 ≤ ennrealNnrealISupDef Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := h_step_34372
      unfold ennrealNnrealISupDef
      refine le_sup_of_le_right (le_iSup₂_of_le aux_sym_4775 ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold aux_sym_4716
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn aux_sym_4775 l') / X.x b ^ Δ.deg aux_sym_4775)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn aux_sym_4775 l')) *
              (O.valuation (X.x b ^ Δ.deg aux_sym_4775))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn aux_sym_4775 l)) *
              (O.valuation (X.x b ^ Δ.deg aux_sym_4775))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight aux_sym_4775 = 0
    · have htop : ennrealNnrealISupDef Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast h_step_21305)] at h_step_5457
        exact top_le_iff.1 h_step_5457
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have aux_sym_799 := aux_sym_4200 t ht
    have e2 : O.valuation (x ^ Δ.weight aux_sym_4775) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight aux_sym_4775 * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := h_step_54261
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ h_step_29846 h_step_33313).1 h0
    push_cast at h
    have hmw : m * Δ.weight aux_sym_4775 ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight aux_sym_4775 ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight aux_sym_4775 * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight aux_sym_4775 : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight aux_sym_4775)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * ennrealNnrealISupDef Δ O) := by gcongr

theorem aux_sym_110 [CharZero L] (h_step_47409 : AuxNs137) (h_step_39245 : AuxNs423) (hLog : auxDef_9426) (X : AuxNs400 L K)
    (Δ : AuxNs4000 X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (aux_sym_1806 : Fin p → Derivation L K K) (h_step_10585 : ∀ a i, aux_sym_1806 a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : auxDef_131 (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      aux_sym_343 aux_sym_1806 w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / aux_sym_343 aux_sym_1806 w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, auxDef_11757 L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • aux_decl_196 L m τ (f i)) ∧
      ∀ e, AuxNs4105 X O → AuxNs5204 E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * ennrealNnrealISupDef Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with h_step_29743
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      auxDef_11757 L p m (D : Set E) (u ^ (m - k) • aux_decl_196 L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold aux_decl_196 at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, h_step_23079, h_step_4656, hy0, hg, h_step_49023⟩ := hO
  have h_step_5862 : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (h_step_23079 a)
  let h_step_15634 : Fin p → E := fun a => ⟨w a, h_step_5862 a⟩
  obtain ⟨j, h_step_18723, h_step_19501⟩ := h_step_39245 L K E p τ h_step_15634 hτ
  have h_step_8172 : aux_sym_14 aux_sym_1806 (fun a => (τ a : K)) = 1 := by
    unfold aux_sym_14
    have h : (Matrix.of fun a b => aux_sym_1806 a (τ b : K)) = 1 := by
      ext a b
      simp [h_step_10585, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have aux_sym_5952 : aux_sym_343 aux_sym_1806 w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := h_step_19501 aux_sym_1806
    rw [h_step_8172, mul_one] at h
    rw [aux_sym_3578, ← h]
  have h_step_1915 : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [aux_sym_5952] at h_step_4656
    exact mul_ne_zero_iff.1 h_step_4656
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 h_step_1915.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have h_step_56098 : ∀ a, h_step_15634 a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [h_step_15634] using h')
  have hj0 : j ≠ 0 := fun h => h_step_1915.2 (by simp [h])
  have h_step_37935 : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have h_step_54515 : (∏ a, h_step_15634 a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => h_step_56098 a
  set g : E := f i * (∏ a, h_step_15634 a) ^ m / j ^ m with h_step_39327
  have hcoe : (((∏ a, h_step_15634 a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have h_step_18697 : ((g : E) : K) = (f i : K) / aux_sym_343 aux_sym_1806 w ^ m := by
    rw [aux_sym_5952, Finset.prod_inv_distrib, h_step_39327, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have h_step_39851 : (j : K) ≠ 0 := h_step_1915.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : aux_decl_196 L m τ (f i) = aux_decl_196 L m h_step_15634 (g / (∏ a, h_step_15634 a) ^ m) := by
    unfold aux_decl_196
    rw [h_step_18723, aux_lem_12471, smul_smul]
    congr 1
    rw [h_step_39327]
    field_simp
  have aux_sym_10642 : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have h_step_54261 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← h_step_18697, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (aux_sym_10642 hy0)))).1 h
  have h_step_21305 : Δ.level ≠ 0 := Δ.aux_sym_1705.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases h_step_49023 with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨aux_sym_4775, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff h_step_21305).1 (h_step_54261.trans (pow_le_one' hy1 m))
  have h_step_234 : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have aux_sym_4348 : ∀ e, AuxNs4105 X O → AuxNs5204 E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * ennrealNnrealISupDef Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * ennrealNnrealISupDef Δ O :=
      one_le_mul (by exact_mod_cast he.aux_sym_233) (by unfold ennrealNnrealISupDef; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * ennrealNnrealISupDef Δ O) := mul_le_mul_right h1 _
  rcases h_step_49023 with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have h_step_25243 : O.valuation (algebraMap E K (∏ a, h_step_15634 a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, aux_sym_4348⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, h_step_15634 a) ^ m, fun _ _ => h_step_15634, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, h_step_25243, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [aux_decl_196]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, aux_sym_4348⟩
      rw [hη]
      exact hR1 h_step_15634 g m h_step_56098 le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.aux_lem_166
    have h_step_4220 : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have aux_sym_1930 : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ h_step_4220 hu1).1 (hn ▸ h_step_234)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le aux_sym_1930
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 h_step_15634 g _ h_step_56098 (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have h_step_37067 := aux_sym_4348 e hP he
    have he0 := he.aux_sym_233
    obtain ⟨-, π, u', hπ, hu', h_step_45439⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (comap_iff_of_ring_hom_lem_7 _ O g (u' ^ n')).1 (by rw [← h_step_29743, hn, map_pow, hu.1.eq hu'])
    have h_step_9735 : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [h_step_45439, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact h_step_37067
    · rw [min_eq_right h]
      exact ennreal_le_lem_9 h_step_47409 X Δ O m e n' (g : K) y x hP π hπ h_step_9735 he0 hy0 h_step_54261 hx1 hyx

end AuxNs5995

open AuxNs5995 in
theorem AuxNs5995 : auxDef_11359 := by
  intro h_step_30675 h_step_47409 h_step_39245 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨h_step_6363, u, hu⟩ := h_step_47409 L E Y D hD
  obtain ⟨hind, -, aux_sym_1806, h_step_10585, hO⟩ :=
    h_step_30675 L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have h_step_15053 : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact h_step_15053.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have h_step_2030 : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      auxDef_11757 L p m (D : Set E) (u ^ (m - k) • aux_decl_196 L m τ (f i)) ∧
      ∀ e, AuxNs4105 X O → AuxNs5204 E O D e →
        (m : ENNReal) / (e * ennrealNnrealISupDef Δ O) ≤ k := by
    intro O h_step_11224
    have h_step_46242 : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := h_step_6363 a
      rw [← h_step_11224, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst h_step_11224
    exact aux_sym_110 h_step_47409 h_step_39245 hLog X Δ p m E τ f i hτ aux_sym_1806 h_step_10585 O u hu (hO O h_step_46242)
  obtain ⟨h_step_47882, h_step_26703⟩ := aux_lem_5192 D
  have hex : ∃ a, auxDef_11757 L p m (D : Set E) (u ^ a • aux_decl_196 L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := h_step_2030 h_step_47882 h_step_26703
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, AuxNs4105 X O → AuxNs5204 E O D e →
        (m : ENNReal) / (e * ennrealNnrealISupDef Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, aux_sym_9143, hk, aux_sym_7917⟩ := h_step_2030 O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, aux_sym_7917⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound h_step_47882 h_step_26703
  refine ⟨u, Nat.find hex, hu.1, aux_le_lem_4070 X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, aux_sym_7917⟩ := hbound O he.1
  exact (aux_sym_7917 e hP he).trans (Nat.cast_le.2 (by omega))

end aux_sym_5167.AuxNs4562
