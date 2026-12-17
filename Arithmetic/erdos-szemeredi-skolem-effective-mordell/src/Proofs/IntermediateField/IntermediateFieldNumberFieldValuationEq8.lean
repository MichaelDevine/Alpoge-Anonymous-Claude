module
public import Proofs.General.AuxLemmas259
public import Proofs.NumberField.NumberFieldFinrankRingHom4
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndep4
public import Proofs.NumberField.NumberFieldRingHomAlgHomEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open Module NumberField IsDedekindDomain AuxNs4886
open scoped NNReal ENNReal nonZeroDivisors

namespace AuxNs303

theorem aux_lem_23551 {K L₁ : Type} [Field K] [NumberField K] [Field L₁] [NumberField L₁] (a : K →+* aux_sym_7787)
    (e : L₁ →+* aux_sym_7787) (c : aux_sym_7787) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (a₂ : L₂ →+* aux_sym_7787)
      (i : K →+* L₂) (i₁ : L₁ →+* L₂) (c₀ : L₂), a₂.comp i = a ∧ a₂.comp i₁ = e ∧ a₂ c₀ = c := by
  let aQ := a.toRatAlgHom
  let aux_sym_1855 := e.toRatAlgHom
  haveI : FiniteDimensional ℚ aQ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aQ).toLinearEquiv
  haveI : FiniteDimensional ℚ aux_sym_1855.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField aux_sym_1855).toLinearEquiv
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {c}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  let F := aQ.fieldRange ⊔ aux_sym_1855.fieldRange ⊔ IntermediateField.adjoin ℚ {c}
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance, algebraMap F aux_sym_7787,
    a.codRestrict F.toSubfield fun x => (le_sup_left.trans le_sup_left : aQ.fieldRange ≤ F) ⟨x, rfl⟩,
    e.codRestrict F.toSubfield fun x => (le_sup_right.trans le_sup_left : aux_sym_1855.fieldRange ≤ F) ⟨x, rfl⟩,
    ⟨c, (le_sup_right : IntermediateField.adjoin ℚ {c} ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ c)⟩,
    ?_, ?_, rfl⟩
  · ext x; rfl
  · ext x; rfl

theorem of_number_field_lem_33 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : AuxNs1953 L K g} {H₁ H₂ : ℝ} (h : auxDef_326 m H₁) (hH : H₁ ≤ H₂) : auxDef_326 m H₂ := by
  obtain ⟨L₁, _, _, a, h⟩ := h
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, hI, hIs, hle⟩ := h L' K' b hb
  exact ⟨I, hI, hIs, hle.trans hH⟩

theorem aux_sym_1586 {x : ℝ≥0} {A A' : ℝ≥0∞} {r : ℕ} (hx : 0 < x) (hA : 0 < A) (hA' : A < ⊤) (hB : 0 < A')
    (hB' : A' < ⊤) (h : (x : ℝ≥0∞) ^ 2 * A' ≤ A ^ r) :
    2 * Real.log x + Real.log A'.toReal ≤ r * Real.log A.toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.pow_ne_top hA'.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal] at h'
  have h_step_51935 : 0 < A.toReal := ENNReal.toReal_pos hA.ne' hA'.ne
  have h_step_35682 : 0 < A'.toReal := ENNReal.toReal_pos hB.ne' hB'.ne
  have hxpos : (0 : ℝ) < x := hx
  have aux_sym_5417 := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) h_step_35682.ne', Real.log_pow, Real.log_pow] at aux_sym_5417
  push_cast at aux_sym_5417
  linarith

theorem aux_sym_3899 {x y : ℝ≥0} {N N' : ℝ≥0∞} {r : ℕ} (hx : x ≠ 0) (h1 : 1 ≤ (y : ℝ≥0∞) * N')
    (h : (x : ℝ≥0∞) * N' ≤ N ^ r) : 1 ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by
  have hxy : x⁻¹ * y * x = y := by rw [mul_comm x⁻¹ y, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc (1 : ℝ≥0∞) ≤ (y : ℝ≥0∞) * N' := h1
    _ = ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N') := by
      rw [← mul_assoc, ← ENNReal.coe_mul, hxy]
    _ ≤ ((x⁻¹ * y : ℝ≥0) : ℝ≥0∞) * N ^ r := by gcongr

end AuxNs303

public theorem aux_lem_19904 : auxDef_10767 := by
  intro h_step_29643 h_step_48224 h_step_5444 h_step_39148 h_step_51424 h_step_28045 K E F _ _ _ _ _ _ a ψ aux_sym_446 L E' F' _ _ _ _ _ _ b ψ' h_step_42591
    g g' r m m' c H hr hc hreg h_step_30317 h_step_5457 hloc h_step_4221 hbelow
  classical
  obtain ⟨L₁, _, _, a₁, hm'⟩ := hbelow
  obtain ⟨e₁, he₁⟩ := (h_step_29643 L b).2.2.2 L₁ a₁
  obtain ⟨L₂, _, _, a₂, iK, i₁, c₀, h_step_47289, hi₁, hc₀⟩ := AuxNs303.aux_lem_23551 a e₁ c
  obtain ⟨⟨K₂, _, _, _, hK₂⟩, hψ₂⟩ := (h_step_48224 K E F a ψ aux_sym_446).2 L₂ iK a₂ h_step_47289
  obtain ⟨ψ₂, h_step_5447, h_step_24997, -⟩ := hψ₂ K₂ hK₂
  letI : Algebra K L₂ := iK.toAlgebra
  obtain ⟨m₂, hx₂, hf₂, ha₂⟩ := aux_lem_24865 g K L₂ E K₂ (algebraMap E K₂) hK₂ m
  obtain ⟨h_step_5006, h_step_7145⟩ := aux_lem_30098 g K L₂ E K₂ (algebraMap E K₂) m m₂ hK₂ hx₂ hf₂ ha₂
  have hj : a₂.comp (i₁.comp a₁) = b := by rw [← RingHom.comp_assoc, hi₁, he₁]
  obtain ⟨⟨h_step_52676, _, _, _, h_step_54299⟩, h_step_16604⟩ := (h_step_48224 L E' F' b ψ' h_step_42591).2 L₂ (i₁.comp a₁) a₂ hj
  obtain ⟨h_step_1666, h_step_27387, h_step_35580, -⟩ := h_step_16604 h_step_52676 h_step_54299
  obtain ⟨I, hI0, h_step_21403, h_step_11902⟩ := hm' L₂ h_step_52676 i₁ h_step_54299
  have h_step_32494 : ∀ e, h_step_1666 (algebraMap E' h_step_52676 e) = ψ' e := fun e => congrArg (· e) h_step_35580
  have aux_sym_2202 : ∀ e, ψ₂ (algebraMap E K₂ e) = ψ e := fun e => congrArg (· e) h_step_24997
  have h_step_36896 : c₀ ≠ 0 := by rintro rfl; exact hc (by rw [← hc₀, map_zero])
  have h_step_11139 : AuxNs146 L₂ (algebraMap E' h_step_52676 ∘ fun j => (m'.coord j : E')) := by
    rw [(h_step_39148 L₂ h_step_52676 F' a₂ h_step_1666 h_step_27387 g' 0 _).1]
    have h := (h_step_39148 L E' F' b ψ' h_step_42591 g' 0 (fun j => (m'.coord j : E'))).1.mp ((h_step_5444 L E' g').1 m').1
    convert h using 1
    funext j
    simp [h_step_32494]
  have hN := h_step_51424 L₂ h_step_52676 F' a₂ h_step_1666 h_step_27387 g' (algebraMap E' h_step_52676 m'.coeff)
    (algebraMap E' h_step_52676 ∘ fun j => (m'.coord j : E')) I h_step_11139 hI0 (by rw [h_step_21403]; rfl)
  set J : FractionalIdeal (𝓞 L₂)⁰ L₂ := FractionalIdeal.spanSingleton (𝓞 L₂)⁰ c₀⁻¹ * I with h_step_5234
  have h_step_35628 : J ≠ 0 :=
    mul_ne_zero ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr (inv_ne_zero h_step_36896)) hI0
  have h_step_16168 : ∀ s : aux_sym_3292, ∃ d ∈ J, 1 ≤ s.v (a₂ d) *
      valuationEnnrealNnrealDef s (ψ₂ m₂.coeff) (fun j => ψ₂ (m₂.coord j)) ^ r := by
    intro s
    obtain ⟨c', h_step_49039, h1⟩ := hN s
    refine ⟨c₀⁻¹ * c', FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h_step_49039, ?_⟩
    have hx : s.v c ≠ 0 := (Valuation.ne_zero_iff s.v).mpr hc
    have hl := hloc s
    simp only [Function.comp_def, h_step_32494] at h1
    simp only [hf₂, hx₂, aux_sym_2202]
    rw [map_mul, map_inv₀, hc₀, map_mul, map_inv₀]
    exact AuxNs303.aux_sym_3899 hx h1 hl
  have hD := h_step_28045 L₂ K₂ F a₂ ψ₂ h_step_5447 g m₂ J r h_step_35628 hr (h_step_5006.mpr h_step_5457) h_step_16168
  refine AuxNs303.of_number_field_lem_33 (h_step_7145 _ hD) ?_
  have hσ : ∀ σ : L₂ →+* ℂ, 2 * Real.log ‖σ c₀‖ +
      Real.log (m'.integralRingHomAlgHomDef (σ.comp (i₁.comp a₁))).toReal ≤ r * Real.log (m.integralRingHomAlgHomDef (σ.comp iK)).toReal := by
    intro σ
    obtain ⟨τ, hτ⟩ := (h_step_29643 L₂ a₂).2.2.1 σ
    have h := h_step_4221 τ
    have hb : τ.comp b = σ.comp (i₁.comp a₁) := by rw [← hj, ← RingHom.comp_assoc, hτ]
    have ha : τ.comp a = σ.comp iK := by rw [← h_step_47289, ← RingHom.comp_assoc, hτ]
    have hcc : τ c = σ c₀ := by rw [← hc₀, ← hτ]; rfl
    rw [hb, ha, hcc] at h
    have hx : 0 < ‖σ c₀‖₊ := nnnorm_pos.mpr ((map_ne_zero σ).mpr h_step_36896)
    have h' := AuxNs303.aux_sym_1586 hx (hreg _).1 (hreg _).2 (h_step_30317 _).1 (h_step_30317 _).2 h
    rwa [coe_nnnorm] at h'
  have hsum : 2 * (∑ σ : L₂ →+* ℂ, Real.log ‖σ c₀‖) +
      ∑ σ : L₂ →+* ℂ, Real.log (m'.integralRingHomAlgHomDef (σ.comp (i₁.comp a₁))).toReal ≤
      r * ∑ σ : L₂ →+* ℂ, Real.log (m.integralRingHomAlgHomDef (σ.comp iK)).toReal := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => hσ σ
  rw [aux_lem_14620 L₂ c₀ h_step_36896] at hsum
  have h_step_7283 : (∑ σ : L₂ →+* ℂ, Real.log (m'.integralRingHomAlgHomDef (σ.comp (i₁.comp a₁))).toReal) / finrank ℚ L₂ =
      (∑ t : L →+* ℂ, Real.log (m'.integralRingHomAlgHomDef t).toReal) / finrank ℚ L := by
    letI : Algebra L L₂ := (i₁.comp a₁).toAlgebra
    haveI : IsScalarTower ℚ L L₂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
    exact AuxNs4712.finrank_ring_hom_eq_of_number_field_lem_5 (K := L) (L := L₂) fun t => Real.log (m'.integralRingHomAlgHomDef t).toReal
  have h_step_16341 : (Algebra.norm ℚ c₀ : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr h_step_36896
  have h_step_15713 : (FractionalIdeal.absNorm I : ℝ) ≠ 0 := by
    exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0
  have h_step_53267 : Real.log (FractionalIdeal.absNorm J) =
      -Real.log |(Algebra.norm ℚ c₀ : ℝ)| + Real.log (FractionalIdeal.absNorm I) := by
    have hinv : Algebra.norm ℚ c₀⁻¹ = (Algebra.norm ℚ c₀)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ h_step_36896, map_one])
    rw [h_step_5234, map_mul, FractionalIdeal.absNorm_span_singleton, hinv, abs_inv, Rat.cast_mul, Rat.cast_inv,
      Rat.cast_abs, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr h_step_16341)) h_step_15713, Real.log_inv]
  have h_step_39460 : ∀ σ : L₂ →+* ℂ, m₂.integralRingHomAlgHomDef σ = m.integralRingHomAlgHomDef (σ.comp iK) := fun σ => ha₂ σ
  beta_reduce at h_step_11902
  rw [← Finset.sum_div] at h_step_11902
  simp only [h_step_39460]
  rw [h_step_53267, ← Finset.sum_div]
  have hn₂ : (0 : ℝ) < finrank ℚ L₂ := by exact_mod_cast Module.finrank_pos
  have aux_sym_6924 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_12771 : (0 : ℝ) < r := by exact_mod_cast hr
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m.integralRingHomAlgHomDef (σ.comp iK)).toReal) = S at hsum ⊢
  generalize (∑ σ : L₂ →+* ℂ, Real.log (m'.integralRingHomAlgHomDef (σ.comp (i₁.comp a₁))).toReal) = T₂ at hsum h_step_7283
  generalize (∑ t : L →+* ℂ, Real.log (m'.integralRingHomAlgHomDef t).toReal) = T at h_step_7283 h_step_11902
  generalize Real.log |(Algebra.norm ℚ c₀ : ℝ)| = N₂ at hsum ⊢
  generalize Real.log (FractionalIdeal.absNorm I : ℝ) = aux_sym_6043 at h_step_11902 ⊢
  generalize (finrank ℚ L₂ : ℝ) = n₂ at hn₂ h_step_7283 h_step_11902 ⊢
  generalize (finrank ℚ L : ℝ) = aux_sym_7517 at aux_sym_6924 h_step_7283 h_step_11902
  generalize (r : ℝ) = rr at h_step_12771 hsum ⊢
  have hT : T₂ = n₂ * (T / aux_sym_7517) := by rw [← h_step_7283]; field_simp
  have key : -((-N₂ + aux_sym_6043) / rr + S / 2) / n₂ ≤ -(aux_sym_6043 / n₂ + T / 2 / aux_sym_7517) / rr := by
    rw [div_le_div_iff₀ hn₂ h_step_12771]
    have e1 : ((-N₂ + aux_sym_6043) / rr + S / 2) * rr = -N₂ + aux_sym_6043 + rr * S / 2 := by
      rw [add_mul, div_mul_cancel₀ _ h_step_12771.ne']; ring
    have e2 : (aux_sym_6043 / n₂ + T / 2 / aux_sym_7517) * n₂ = aux_sym_6043 + T₂ / 2 := by
      rw [add_mul, div_mul_cancel₀ _ hn₂.ne', hT]; ring
    rw [neg_mul, neg_mul, e1, e2]
    linarith
  have h2 := div_le_div_of_nonneg_right h_step_11902 h_step_12771.le
  linarith

end aux_sym_5167.aux_sym_6953.Dual
