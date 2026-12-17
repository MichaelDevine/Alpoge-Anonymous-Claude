import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.NumberField.NumberFieldPlaceFinrank19

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G.AuxNs3255

open aux_sym_8266 aux_sym_8266.G NumberField IsDedekindDomain IntermediateField

theorem aux_lem_13080 : G.numberFieldDef_183 := by
  intro F _ _ y q
  have hy : aux_sym_3975 y ≠ 0 := fun h => by have := congrFun h 0; simp [aux_sym_3975] at this
  have hq : aux_sym_3975 q ≠ 0 := fun h => by have := congrFun h 0; simp [aux_sym_3975] at this
  let f : Fin 11 → Fin 6 × Fin 6 :=
    ![(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(0,2),(0,3),(0,4),(0,5)]
  have aux_sym_6589 : Core.aux_sym_3542 y q = (fun a : Fin 6 × Fin 6 => aux_sym_3975 y a.1 * aux_sym_3975 q a.2) ∘ f := by
    funext i; fin_cases i <;> simp [Core.aux_sym_3542, aux_sym_3975, f]
  rw [aux_sym_6589, ← Height.logHeight_fun_mul_eq hy hq]
  exact Height.logHeight_comp_le f _

theorem aux_eq_zero_lem_1536 {F : Type} [Field F] [CharZero F] {x : F} (hx : ¬ IsIntegral ℚ x) : aux_decl_372 x = 0 := by
  simp [aux_decl_372, absLogHeight₁, absMulHeight₁, hx]

theorem aux_lem_24975 : G.logDef_9 := by
  intro F _ _ x
  by_cases hx : IsIntegral ℚ x
  · haveI : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    haveI : NumberField ℚ⟮x⟯ := {}
    have hg : algebraMap ℚ⟮x⟯ F (AdjoinSimple.gen ℚ x) = x := AdjoinSimple.algebraMap_gen ℚ x
    have a1 := aux_lem_33105 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)
    have a2 := aux_lem_33105 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (1 - AdjoinSimple.gen ℚ x)
    have a3 := aux_lem_33105 ℚ⟮x⟯ F (algebraMap ℚ⟮x⟯ F) (AdjoinSimple.gen ℚ x)⁻¹
    rw [map_sub, map_one, hg] at a2
    rw [map_inv₀, hg] at a3
    rw [hg] at a1
    have aux_sym_8407 := aux_lem_28578 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)
    have aux_sym_6691 := aux_lem_28578 ℚ⟮x⟯ (1 - AdjoinSimple.gen ℚ x)
    have aux_sym_5404 := aux_lem_28578 ℚ⟮x⟯ (AdjoinSimple.gen ℚ x)⁻¹
    have c := Height.logHeight₁_sub_le (1 : ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
    rw [Height.logHeight₁_one, totalWeight_eq_finrank, aux_sym_8407, aux_sym_6691] at c
    rw [Height.logHeight₁_inv, aux_sym_8407] at aux_sym_5404
    have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮x⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
    constructor
    · rw [a1, a2]
      have : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * aux_decl_372 (1 - AdjoinSimple.gen ℚ x) ≤
          (Module.finrank ℚ ℚ⟮x⟯ : ℝ) * (aux_decl_372 (AdjoinSimple.gen ℚ x) + Real.log 2) := by linarith
      exact le_of_mul_le_mul_left this hd
    · rw [a1, a3]
      exact (mul_left_cancel₀ hd.ne' aux_sym_5404).symm
  · have h1 : ¬ IsIntegral ℚ (1 - x) := fun h => hx (by
      have := (isIntegral_one (R := ℚ) (B := F)).sub h
      simpa using this)
    have h2 : ¬ IsIntegral ℚ x⁻¹ := fun h => hx (by simpa using h.inv)
    rw [aux_eq_zero_lem_1536 hx, aux_eq_zero_lem_1536 h1, aux_eq_zero_lem_1536 h2]
    exact ⟨by have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); linarith, rfl⟩

theorem aux_lem_3479 : G.numberFieldPlaceDef_2 := by
  intro F _ _
  exact ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.1 h,
    fun w x => by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]⟩

section Ab
variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem aux_sym_8353 (x : F) : Core.numberFieldDef_19 w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_eq_one_iff (w.valuation F x)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero w) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w).ne'

theorem aux_lem_29567 (x : F) : Core.numberFieldDef_19 w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem ideal_le_lem_5 (x : F) (h : Core.numberFieldDef_19 w x < 1) : Core.numberFieldDef_19 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    unfold Core.numberFieldDef_19
    rw [map_zero]; positivity
  have aux_sym_6589 : w.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have he : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [Core.numberFieldDef_19, NumberField.HeightOneSpectrum.adicAbv_def, WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589] at h ⊢
  push_cast at h ⊢
  have hn := (zpow_lt_one_iff_right₀ he).1 h
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ he.le (by omega)

theorem aux_iff_lem_1081 (m : ℤ) : Core.numberFieldDef_19 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.numberFieldDef_19 w (m : F) < 1) := by
  refine ⟨NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w m, ?_⟩
  have := w.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) (m : 𝓞 F)
  rw [map_intCast] at this
  exact this.symm

theorem iff_of_prime_lem_10 (p : ℕ) (hp : p.Prime) (h_step_38512 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) :
    (m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m := by
  constructor
  · intro hm
    by_contra hnd
    have hc : IsCoprime (p : ℤ) m := (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp)).2 hnd
    obtain ⟨a, b, hab⟩ := hc
    have h1 : ((a * p + b * m : ℤ) : 𝓞 F) ∈ w.asIdeal := by
      push_cast
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h_step_38512) (w.asIdeal.mul_mem_left _ hm)
    rw [hab] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))
  · rintro ⟨k, rfl⟩
    push_cast
    exact w.asIdeal.mul_mem_right _ h_step_38512

theorem ideal_le_of_prime_lem_2 (p : ℕ) (hp : p.Prime) (h_step_38512 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
  have h1 : ((Ideal.absNorm w.asIdeal : ℤ) : 𝓞 F) ∈ w.asIdeal := by
    have := Ideal.absNorm_mem w.asIdeal
    simpa using this
  have h2 := (iff_of_prime_lem_10 w p hp h_step_38512 _).1 h1
  have h3 : p ∣ Ideal.absNorm w.asIdeal := by exact_mod_cast h2
  have h4 : 0 < Ideal.absNorm w.asIdeal := lt_trans one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  exact_mod_cast Nat.le_of_dvd h4 h3

theorem aux_iff_lem_357 : ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.numberFieldDef_19 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.numberFieldDef_19 w x = 1) := by
  refine ⟨(w.valuation F).valuationSubring, fun x => ?_⟩
  have he := Valuation.isEquiv_valuation_valuationSubring (w.valuation F)
  exact ⟨by rw [aux_lem_29567]; exact (he.le_one_iff_le_one).symm, by rw [aux_sym_8353]; exact (he.eq_one_iff_eq_one).symm⟩

end Ab

theorem aux_lem_25017 : G.numberFieldIdealPrimeDef := by
  intro F _ _ w
  exact ⟨aux_sym_8353 w, aux_lem_29567 w, ideal_le_lem_5 w, aux_iff_lem_1081 w, fun p hp h_step_38512 => ⟨ideal_le_of_prime_lem_2 w p hp h_step_38512, iff_of_prime_lem_10 w p hp h_step_38512⟩, aux_iff_lem_357 w⟩



end aux_sym_8266.G.AuxNs3255

namespace aux_sym_8266.G

theorem aux_lem_12837 : numberFieldDef_183 := AuxNs3255.aux_lem_13080

theorem aux_lem_12100 : logDef_9 := AuxNs3255.aux_lem_24975

theorem aux_lem_1698 : numberFieldPlaceDef_2 := AuxNs3255.aux_lem_3479

theorem aux_lem_30495 : numberFieldIdealPrimeDef := AuxNs3255.aux_lem_25017

end aux_sym_8266.G
