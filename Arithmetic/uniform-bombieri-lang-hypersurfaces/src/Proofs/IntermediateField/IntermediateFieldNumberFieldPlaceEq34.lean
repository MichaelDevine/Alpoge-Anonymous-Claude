import Proofs.Galois.GaloisNumberFieldPlace2
import Proofs.Galois.GaloisIntermediateFieldNumberField23

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone
open MvPolynomial NumberField aux_sym_279

section AuxNs2209
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem place_eq_lem_7 (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, h_step_32599⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have aux_sym_8036 : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← h_step_32599]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, aux_sym_8036⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact h_step_32599

private theorem of_number_field_place_lem_21 {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (aux_sym_6589 : v ∉ aux_sym_325 E S) :
    v₁ ∉ aux_sym_325 E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact aux_sym_6589 ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem alg_hom_lt_of_place_lem (hR : AuxNs206) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, aux_sym_5406⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, aux_sym_5406⟩
end AuxNs2209

section Integers
variable {L : Type} [Field L] [NumberField L]

private def placeDef_24 (v : FinitePlace L) : ValuationSubring L where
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

private theorem iff_of_place_lem_19 (v : FinitePlace L) (y : L) : y ∈ placeDef_24 v ↔ v y ≤ 1 := Iff.rfl

private theorem iff_of_place_lem_6 (v : FinitePlace L) (y : L) :
    (placeDef_24 v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (placeDef_24 v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((placeDef_24 v).valuation_le_one_iff t).trans (iff_of_place_lem_19 v t)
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
    calc (1 : _) = (placeDef_24 v).valuation y * (placeDef_24 v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (placeDef_24 v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem aux_lem_11939 : auxDef_2552 := by
  intro _ h_step_18817 h_step_11635 h_step_52414 Q F E _ _ _ _ _ x x' S hL hM hG v aux_sym_6589 hW
  obtain ⟨h_step_32494, h_step_6886, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := place_eq_lem_7 (E₁ := E₁) v
  obtain ⟨k, hk, aux_sym_5406⟩ := alg_hom_lt_of_place_lem h_step_11635 v v₁ hv₁
  have h_step_46980 := of_number_field_place_lem_21 S v v₁ hv₁ aux_sym_6589
  set ρ := algebraMap E E₁ with hρ
  have h_step_2683 : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, aux_sym_5406, hW, one_pow]
  obtain ⟨-, -, hS⟩ := h_step_18817 Q E E₁ ρ x' ν hL h_step_32494 hν
  obtain ⟨hsplit, -, -⟩ := hS h_step_6886
  have h_step_44015 : algebraMap F E₁ ∘ x = Q.aux_sym_226 ν (ρ ∘ x') := hx
  rw [← h_step_44015] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, h_step_44515⟩ := hG E₁ hsplit v₁ h_step_46980 h_step_2683
  set μ' := algebraMap F E₁ μ * ν with h_step_32292
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have aux_sym_3318 : algebraMap F E₁ ∘ Q.aux_sym_226 μ x = Q.aux_sym_226 μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun h_step_44015 q
    simp only [Function.comp_apply, System.aux_sym_226] at hq ⊢
    rw [map_mul, map_zpow₀, hq, h_step_32292, mul_zpow, mul_assoc]
  rw [aux_sym_3318] at hz₁
  obtain ⟨h_step_18849, -, hS₁⟩ := h_step_18817 Q E E₁ ρ x' μ' hL h_step_32494 hμ'
  obtain ⟨-, h_step_39156, -⟩ := hS₁ h_step_6886
  rw [h_step_39156] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := placeDef_24 v₁
  have aux_sym_1515 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := iff_of_place_lem_6 v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O h_step_18849 ((aux_sym_1515 _).2 h_step_2683) _
    (by rw [h_step_39156]; exact ⟨z, hz, rfl⟩)
    (fun q => (iff_of_place_lem_19 v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (aux_sym_1515 _).2 hl⟩)
  rw [aux_sym_1515] at hp1
  simp only at hp1 hint h_step_44515 hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have aux_sym_1930 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have h_step_48820 : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at h_step_2683
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.aux_sym_226, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with h_step_55017
  have h_step_45051 : η ^ n = Q.aux_sym_226 μ' (ρ ∘ z.2) p := by
    rw [System.aux_sym_226, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, h_step_55017, mul_pow, map_pow]
  have h_step_21851 : v₁ η = 1 := by
    have h := hp1
    rw [← h_step_45051, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) aux_sym_1930).1 h
  have h_step_25833 : η ≠ 0 := fun h => by simp [h] at h_step_21851
  have h_step_30364 : ρ a ≠ 0 := by
    intro h; apply h_step_25833; rw [h_step_55017, h, mul_zero]
  have hz' : ρ ∘ Q.aux_sym_226 a⁻¹ z.2 = Q.aux_sym_226 η⁻¹ (Q.aux_sym_226 μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.aux_sym_226, map_mul, map_zpow₀, map_inv₀]
    rw [h_step_55017, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((aux_sym_1515 _).2 (by rw [map_inv₀, h_step_21851, inv_one]))
  rw [aux_sym_1515] at hl
  have h_step_2894 : ∀ q, v₁ (Q.aux_sym_226 η⁻¹ (Q.aux_sym_226 μ' (ρ ∘ z.2)) q) = v₁ (Q.aux_sym_226 μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.aux_sym_226 μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, h_step_21851, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.aux_sym_226 a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.aux_sym_226 a⁻¹ z.2 q) = (ρ ∘ Q.aux_sym_226 a⁻¹ z.2) q from rfl, hz', h_step_2894]
      exact hint q
    rw [aux_sym_5406] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.aux_sym_226 a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [aux_sym_5406] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.aux_sym_226 μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.aux_sym_226 μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : intermediateFieldAlgHomDef_19 F v₁ (insert η (Set.range (Q.aux_sym_226 μ' (ρ ∘ z.2)))) := by
    refine h_step_52414 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.aux_sym_226 μ' (ρ ∘ z.2) p)) h_step_44515
      (Polynomial.monic_X_pow_sub_C _ aux_sym_1930) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) aux_sym_1930
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h_step_45051, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, h_step_21851, one_pow,
        mul_one, h_step_48820]
  intro b hb
  have h_step_29504 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.aux_sym_226 μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have aux_sym_5060 : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.aux_sym_226 μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.aux_sym_226 a⁻¹ x') (Q.aux_sym_226 a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun h_step_44015 q
      simp only [Function.comp_apply, System.aux_sym_226] at hq
      have h_step_47683 : IsScalarTower.toAlgHom F E E₁ (Q.aux_sym_226 a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.aux_sym_226, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [h_step_55017, h_step_32292]
        field_simp
      rw [h_step_47683]
      exact mul_mem (zpow_mem (inv_mem h_step_29504) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have h_step_3271 : IsScalarTower.toAlgHom F E E₁ (Q.aux_sym_226 a⁻¹ z.2 q) = Q.aux_sym_226 η⁻¹ (Q.aux_sym_226 μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [h_step_3271]
      show η⁻¹ ^ Q.wt q * Q.aux_sym_226 μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem h_step_29504) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ aux_sym_5060
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, aux_sym_5406, aux_sym_5406] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end aux_sym_5167.aux_sym_7962.Cone
