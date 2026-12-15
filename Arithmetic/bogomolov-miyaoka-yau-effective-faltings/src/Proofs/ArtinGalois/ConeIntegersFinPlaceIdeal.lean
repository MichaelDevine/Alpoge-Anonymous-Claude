import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField MatrixLinearNs110

section WittSubspaceNs360
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem fin_place_ideal_eq_lem_4 (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, h_val_hyp_196⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have coeff_ne_zero_of_val_lem : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← h_val_hyp_196]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, coeff_ne_zero_of_val_lem⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact h_val_hyp_196

private theorem artin_galois_prop_of_fin_place_ideal_lem {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (core_arithmetic_eq_lem_15176 : v ∉ InjSurjStruct E S) :
    v₁ ∉ InjSurjStruct E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact core_arithmetic_eq_lem_15176 ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem artin_galois_eq_of_fin_place_ideal_lem (hR : CoreArithmeticNs102) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, deriv_coeff_nat_deg_le_lem_6⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, deriv_coeff_nat_deg_le_lem_6⟩
end WittSubspaceNs360

section Integers
variable {L : Type} [Field L] [NumberField L]

private def finPlaceDef_12 (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem fin_place_val_iff_lem_2 (v : FinitePlace L) (y : L) : y ∈ finPlaceDef_12 v ↔ v y ≤ 1 := Iff.rfl

private theorem val_iff_of_fin_place_lem_2 (v : FinitePlace L) (y : L) :
    (finPlaceDef_12 v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (finPlaceDef_12 v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((finPlaceDef_12 v).valuation_le_one_iff t).trans (fin_place_val_iff_lem_2 v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (finPlaceDef_12 v).valuation y * (finPlaceDef_12 v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (finPlaceDef_12 v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem artin_galois_eq_lem_3666 : IsWittSubspaceEqPred286 := by
  intro _ h_step_hyp_21286 h_step_hyp_13192 h_step_hyp_59232 Q F E _ _ _ _ _ x x' S hL hM hG v core_arithmetic_eq_lem_15176 hW
  obtain ⟨h_step_hyp_36812, h_step_hyp_7824, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := fin_place_ideal_eq_lem_4 (E₁ := E₁) v
  obtain ⟨k, hk, deriv_coeff_nat_deg_le_lem_6⟩ := artin_galois_eq_of_fin_place_ideal_lem h_step_hyp_13192 v v₁ hv₁
  have h_eq_hyp_8190 := artin_galois_prop_of_fin_place_ideal_lem S v v₁ hv₁ core_arithmetic_eq_lem_15176
  set ρ := algebraMap E E₁ with hρ
  have h_step_hyp_3104 : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, deriv_coeff_nat_deg_le_lem_6, hW, one_pow]
  obtain ⟨-, -, hS⟩ := h_step_hyp_21286 Q E E₁ ρ x' ν hL h_step_hyp_36812 hν
  obtain ⟨hsplit, -, -⟩ := hS h_step_hyp_7824
  have h_step_hyp_49714 : algebraMap F E₁ ∘ x = Q.tensorLiouvilleDef_6 ν (ρ ∘ x') := hx
  rw [← h_step_hyp_49714] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, h_step_hyp_50286⟩ := hG E₁ hsplit v₁ h_eq_hyp_8190 h_step_hyp_3104
  set μ' := algebraMap F E₁ μ * ν with h_step_hyp_36594
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have nat_deg_eq_of_mvpoly_poly_lem_12 : algebraMap F E₁ ∘ Q.tensorLiouvilleDef_6 μ x = Q.tensorLiouvilleDef_6 μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun h_step_hyp_49714 q
    simp only [Function.comp_apply, System.tensorLiouvilleDef_6] at hq ⊢
    rw [map_mul, map_zpow₀, hq, h_step_hyp_36594, mul_zpow, mul_assoc]
  rw [nat_deg_eq_of_mvpoly_poly_lem_12] at hz₁
  obtain ⟨h_step_hyp_21324, -, hS₁⟩ := h_step_hyp_21286 Q E E₁ ρ x' μ' hL h_step_hyp_36812 hμ'
  obtain ⟨-, h_step_hyp_44314, -⟩ := hS₁ h_step_hyp_7824
  rw [h_step_hyp_44314] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := finPlaceDef_12 v₁
  have zmodDef_48 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := val_iff_of_fin_place_lem_2 v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O h_step_hyp_21324 ((zmodDef_48 _).2 h_step_hyp_3104) _
    (by rw [h_step_hyp_44314]; exact ⟨z, hz, rfl⟩)
    (fun q => (fin_place_val_iff_lem_2 v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (zmodDef_48 _).2 hl⟩)
  rw [zmodDef_48] at hp1
  simp only at hp1 hint h_step_hyp_50286 hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have h_eq_hyp_8526 : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at h_step_hyp_3104
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.tensorLiouvilleDef_6, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with h_step_hyp_62146
  have h_step_hyp_50880 : η ^ n = Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) p := by
    rw [System.tensorLiouvilleDef_6, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, h_step_hyp_62146, mul_pow, map_pow]
  have h_le_hyp_6070 : v₁ η = 1 := by
    have h := hp1
    rw [← h_step_hyp_50880, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) core_arithmetic_le_lem_1142).1 h
  have h_lt_hyp_1032 : η ≠ 0 := fun h => by simp [h] at h_le_hyp_6070
  have h_supp_subset_hyp_14 : ρ a ≠ 0 := by
    intro h; apply h_lt_hyp_1032; rw [h_step_hyp_62146, h, mul_zero]
  have hz' : ρ ∘ Q.tensorLiouvilleDef_6 a⁻¹ z.2 = Q.tensorLiouvilleDef_6 η⁻¹ (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.tensorLiouvilleDef_6, map_mul, map_zpow₀, map_inv₀]
    rw [h_step_hyp_62146, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((zmodDef_48 _).2 (by rw [map_inv₀, h_le_hyp_6070, inv_one]))
  rw [zmodDef_48] at hl
  have h_step_hyp_3336 : ∀ q, v₁ (Q.tensorLiouvilleDef_6 η⁻¹ (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)) q) = v₁ (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, h_le_hyp_6070, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.tensorLiouvilleDef_6 a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.tensorLiouvilleDef_6 a⁻¹ z.2 q) = (ρ ∘ Q.tensorLiouvilleDef_6 a⁻¹ z.2) q from rfl, hz', h_step_hyp_3336]
      exact hint q
    rw [deriv_coeff_nat_deg_le_lem_6] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [deriv_coeff_nat_deg_le_lem_6] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : IsFinPlaceExistsPred10 F v₁ (insert η (Set.range (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)))) := by
    refine h_step_hyp_59232 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) p)) h_step_hyp_50286
      (Polynomial.monic_X_pow_sub_C _ core_arithmetic_le_lem_1142) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) core_arithmetic_le_lem_1142
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h_step_hyp_50880, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, h_le_hyp_6070, one_pow,
        mul_one, h_eq_hyp_8526]
  intro b hb
  have h_mem_hyp_2258 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have mvpoly_poly_coeff_eq_lem_106 : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.tensorLiouvilleDef_6 a⁻¹ x') (Q.tensorLiouvilleDef_6 a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun h_step_hyp_49714 q
      simp only [Function.comp_apply, System.tensorLiouvilleDef_6] at hq
      have h_mem_hyp_3724 : IsScalarTower.toAlgHom F E E₁ (Q.tensorLiouvilleDef_6 a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.tensorLiouvilleDef_6, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [h_step_hyp_62146, h_step_hyp_36594]
        field_simp
      rw [h_mem_hyp_3724]
      exact mul_mem (zpow_mem (inv_mem h_mem_hyp_2258) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have h_step_hyp_3718 : IsScalarTower.toAlgHom F E E₁ (Q.tensorLiouvilleDef_6 a⁻¹ z.2 q) = Q.tensorLiouvilleDef_6 η⁻¹ (Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [h_step_hyp_3718]
      show η⁻¹ ^ Q.wt q * Q.tensorLiouvilleDef_6 μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem h_mem_hyp_2258) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ mvpoly_poly_coeff_eq_lem_106
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end Arithmetic2.MilnorWood.Cone
