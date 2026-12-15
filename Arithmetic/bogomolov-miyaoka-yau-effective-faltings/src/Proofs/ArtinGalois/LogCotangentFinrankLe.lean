import Proofs.ArtinGalois.LogCotangentIdealNormIdeal

noncomputable section
namespace Corollaries.LogCotangent
namespace ArtinGaloisNs698
open NumberField ExplicitBounds.PolynomialRingsNs24 ArtinGaloisRingNs IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

theorem finrank_val_le_lem (K : Type) [Field K] [NumberField K] (ι : K →+* PadicAlgCl p) :
    -WithZero.log ((Place.primeSpectrumIdealDef_10 ι).valuation K (p : K)) ≤ Module.finrank ℚ K := by
  set v := Place.primeSpectrumIdealDef_10 ι
  set n := Module.finrank ℚ K
  have hp := (Fact.out : p.Prime)
  by_contra h
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e : v.valuation K (p : K) = v.intValuation (p : 𝓞 K) := by
    rw [← v.valuation_of_algebraMap (K := K) (p : 𝓞 K)]
    simp
  have h1 : v.intValuation (p : 𝓞 K) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    rw [← e, ← WithZero.exp_log ((map_ne_zero (v.valuation K)).2 hp0), WithZero.exp_le_exp]
    push_cast
    omega
  have h3 : Ideal.absNorm v.asIdeal ^ (n + 1) ∣ p ^ n := by
    rw [← map_pow, ← ideal_norm_ideal_finrank_eq_lem K p]
    exact map_dvd Ideal.absNorm ((v.intValuation_le_pow_iff_dvd _ _).1 h1)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1
    (ideal_norm_ideal_finrank_dvd_lem ((Place.ideal_iff_lem_22 ι).2 dvd_rfl))
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hj
    exact v.isPrime.ne_top hj
  rw [hj, ← pow_mul] at h3
  have h4 := (Nat.pow_le_pow_iff_right hp.one_lt).1 (Nat.le_of_dvd (pow_pos hp.pos _) h3)
  have h5 : n + 1 ≤ j * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
  omega

theorem mvpoly_poly_le_of_submodule_lem_2 (K : artinGaloisDef_1604) [NumberField K] (eA : artinGaloisDef_782 →+* PadicAlgCl p) :
    ∃ π : artinGaloisDef_782, ∀ w ∈ K, (p : ℝ)⁻¹ ≤ ‖eA w‖ → ‖eA w‖ ≤ 1 →
      ∃ m ≤ Module.finrank ℚ K, ‖eA w‖ = ‖eA π‖ ^ m := by
  let ι : K →+* PadicAlgCl p := eA.comp (algebraMap K artinGaloisDef_782)
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer K (Place.primeSpectrumIdealDef_10 ι)
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hc0 : 0 < ‖ι π‖ := norm_pos_iff.2 ((map_ne_zero ι).2 nat_deg_lt_fld_2)
  have hc1 : ‖ι π‖ ≤ 1 := (Place.val_norm_iff_lem_10 ι).1 (by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num)
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  have hpn : ‖ι (p : K)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact AbelianHeightsNs2.norm_lt_lem_10
  have hk := Place.val_norm_eq_lem_2 ι hπ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : K) ≠ 0)
  rw [hpn] at hk
  have hn : ‖ι π‖ ^ Module.finrank ℚ K ≤ (p : ℝ)⁻¹ := by
    rw [hk, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hc0 hc1 (finrank_val_le_lem K ι)
  refine ⟨π, fun w hw hlo hhi => ?_⟩
  have h_step_hyp_21172 : (⟨w, hw⟩ : K) ≠ 0 := fun h => by
    have : w = 0 := congrArg Subtype.val h
    rw [this, map_zero, norm_zero] at hlo
    exact absurd hlo (not_le.2 hp0)
  have hm := Place.val_norm_eq_lem_2 ι hπ h_step_hyp_21172
  set m := -WithZero.log ((Place.primeSpectrumIdealDef_10 ι).valuation K ⟨w, hw⟩)
  change ‖eA w‖ = ‖ι π‖ ^ m at hm
  have hm0 : 0 ≤ m := by
    by_contra h
    have := one_lt_zpow_of_neg₀ hc0 (lt_of_le_of_ne hc1 fun h1 => by
      rw [h1, one_zpow] at hk
      exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne hk) (not_le.1 h)
    rw [← hm] at this
    exact absurd hhi (not_le.2 this)
  lift m to ℕ using hm0 with m' hm'
  rw [zpow_natCast] at hm
  refine ⟨m', ?_, hm⟩
  by_contra h
  have hc : ‖ι π‖ < 1 := lt_of_le_of_ne hc1 fun h1 => by
    rw [h1, one_zpow] at hk
    exact (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).ne hk
  have := pow_lt_pow_right_of_lt_one₀ hc0 hc (not_le.1 h)
  rw [← hm] at this
  linarith

variable {k E : Type} [Field k] [NumberField k] [Field E] [CharZero E] [Algebra k E] [IsAlgClosure k E]

theorem finrank_ncard_val_exists_lem (F : IntermediateField k E) [FiniteDimensional k F] (φ : E ≃ₐ[ℚ] artinGaloisDef_782)
    (eA : artinGaloisDef_782 →+* PadicAlgCl p) :
    {γ | (artinGaloisDef_208 (eA.comp (φ : E →+* artinGaloisDef_782))).valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a,
      (∀ τ ∈ F.fixingSubgroup, IsNormLePred4 (artinGaloisDef_208 (eA.comp (φ : E →+* artinGaloisDef_782))) 1 τ → τ a = a) ∧
        (artinGaloisDef_208 (eA.comp (φ : E →+* artinGaloisDef_782))).valuation a = γ}.encard ≤
      (Module.finrank ℚ k * Module.finrank k F + 1 : ℕ) := by
  set coreArithmeticDef_222 := eA.comp (φ : E →+* artinGaloisDef_782)
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  let F' : artinGaloisDef_1604 := (F.restrictScalars ℚ).map (φ : E →ₐ[ℚ] artinGaloisDef_782)
  have hF : FiniteDimensional ℚ F := Module.Finite.trans k F
  have : FiniteDimensional ℚ (F.restrictScalars ℚ) := hF
  have : FiniteDimensional ℚ F' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] artinGaloisDef_782)).toLinearEquiv
  have : NumberField F' := ⟨⟩
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ F' = Module.finrank ℚ k * Module.finrank k F := by
    rw [← (IntermediateField.equivMap (F.restrictScalars ℚ) (φ : E →ₐ[ℚ] artinGaloisDef_782)).toLinearEquiv.finrank_eq,
      Module.finrank_mul_finrank ℚ k F]
    rfl
  have hmem : ∀ x ∈ F, φ x ∈ F' := fun x hx => ⟨x, hx, rfl⟩
  have step : ∀ a : E, (∀ τ ∈ F.fixingSubgroup, IsNormLePred4 (artinGaloisDef_208 coreArithmeticDef_222) 1 τ → τ a = a) →
      ∃ w : F', ‖coreArithmeticDef_222 a‖ = ‖eA w‖ := fun a ha => by
    refine Place.artin_galois_eq_lem_10572 F' p eA (φ a) fun g hg => ?_
    let τ : E ≃ₐ[k] E := AlgEquiv.ofRingEquiv (f := (φ.toRingEquiv.trans g.1).trans φ.symm.toRingEquiv)
      fun c => φ.injective (by
        change φ (φ.symm (g.1 (φ (algebraMap k E c)))) = φ (algebraMap k E c)
        rw [φ.apply_symm_apply]
        exact g.2 _ (hmem _ (F.algebraMap_mem c)))
    have hτ : ∀ x, φ (τ x) = g.1 (φ x) := fun x => φ.apply_symm_apply _
    have h_mem_hyp_1220 : τ ∈ F.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => φ.injective (by
      rw [hτ]; exact g.2 _ (hmem x hx))
    have h_step_hyp_33114 : IsNormLePred4 (artinGaloisDef_208 coreArithmeticDef_222) 1 τ := artin_galois_prop_of_norm_lem_10 coreArithmeticDef_222 τ 1 fun b hb => by
      change ‖eA (φ (τ b - b ^ 1))‖ < 1
      rw [map_sub, hτ, map_pow]
      exact hg (φ b) hb
    rw [← hτ, ha τ h_mem_hyp_1220 h_step_hyp_33114]
  obtain ⟨π, hN⟩ := mvpoly_poly_le_of_submodule_lem_2 F' eA
  have hsub : {γ | (artinGaloisDef_208 coreArithmeticDef_222).valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a,
      (∀ τ ∈ F.fixingSubgroup, IsNormLePred4 (artinGaloisDef_208 coreArithmeticDef_222) 1 τ → τ a = a) ∧ (artinGaloisDef_208 coreArithmeticDef_222).valuation a = γ} ⊆
      (fun m => (artinGaloisDef_208 coreArithmeticDef_222).valuation (φ.symm (π ^ m))) '' (Finset.range (Module.finrank ℚ F' + 1) : Set ℕ) := by
    rintro γ ⟨hlo, hhi, a, ha, rfl⟩
    have hp : ‖coreArithmeticDef_222 (p : E)‖ = (p : ℝ)⁻¹ := by rw [map_natCast]; exact AbelianHeightsNs2.norm_lt_lem_10
    rw [val_norm_iff_lem, hp] at hlo
    rw [← map_one (artinGaloisDef_208 coreArithmeticDef_222).valuation, val_norm_iff_lem, map_one, norm_one] at hhi
    obtain ⟨w, hw⟩ := step a ha
    obtain ⟨m, hm, hmw⟩ := hN w w.2 (hw ▸ hlo) (hw ▸ hhi)
    refine ⟨m, by simpa [Nat.lt_succ_iff] using hm, ?_⟩
    rw [val_norm_iff_lem_2]
    change ‖eA (φ (φ.symm (π ^ m)))‖ = ‖coreArithmeticDef_222 a‖
    rw [φ.apply_symm_apply, map_pow, norm_pow, hw, hmw]
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_image_le _ _
    _ = _ := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, IsPolyCoeffNatDegLePred6]

end ArtinGaloisNs698
end Corollaries.LogCotangent
