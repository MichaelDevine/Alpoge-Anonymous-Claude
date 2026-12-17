module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler7

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open AuxNs3019.AuxNs6255

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma valuation_power_series_lt_lem (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def valuationLaurentRingHomDef (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma valuation_eq_of_laurent_alg_hom_lem (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    valuationLaurentRingHomDef ψ x = Valued.v (ψ x) :=
  rfl

private lemma alg_hom_le_of_laurent_lem_2 (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    valuationLaurentRingHomDef ψ (algebraMap k E c) ≤ 1 := by
  rw [valuation_eq_of_laurent_alg_hom_lem, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma power_series_alg_hom_lt_of_laurent_lem (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    valuationLaurentRingHomDef ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [valuation_eq_of_laurent_alg_hom_lem, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact valuation_power_series_lt_lem s

private lemma le_of_laurent_alg_hom_lem_6 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : valuationLaurentRingHomDef ψ x ≤ 1 := by
  set w := valuationLaurentRingHomDef ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (alg_hom_le_of_laurent_lem_2 ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma alg_hom_eq_of_laurent_lem_6 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (le_of_laurent_alg_hom_lem_6 ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : valuationLaurentRingHomDef ψ z < 1 := power_series_alg_hom_lt_of_laurent_lem ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra aux_sym_8036
  have h_step_18726 : z ≠ 0 := sub_ne_zero.2 (Ne.symm aux_sym_8036)
  have hinv : valuationLaurentRingHomDef ψ z⁻¹ ≤ 1 :=
    le_of_laurent_alg_hom_lem_6 ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((valuationLaurentRingHomDef ψ).val_lt_one_iff h_step_18726).1 hz).not_ge hinv

theorem aux_lem_27800 : powerSeriesLaurentAlgHomDef := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (valuationLaurentRingHomDef ψ)
  refine ⟨fun x hx => alg_hom_eq_of_laurent_lem_6 ψ hx,
    (valuationLaurentRingHomDef ψ).valuationSubring,
    ⟨alg_hom_le_of_laurent_lem_2 ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (power_series_alg_hom_lt_of_laurent_lem ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (power_series_alg_hom_lt_of_laurent_lem ψ hs.symm)⟩

end AuxNs3019.AuxNs4487
