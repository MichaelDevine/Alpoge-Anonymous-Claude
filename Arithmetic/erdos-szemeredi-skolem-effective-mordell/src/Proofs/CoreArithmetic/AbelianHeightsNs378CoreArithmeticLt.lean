module
public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Corollaries.Curves

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma core_arithmetic_lt_lem_800 (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def coreArithmeticDef_1854 (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma core_arithmetic_eq_lem_5476 (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    coreArithmeticDef_1854 ψ x = Valued.v (ψ x) :=
  rfl

private lemma core_arithmetic_le_lem_4256 (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    coreArithmeticDef_1854 ψ (algebraMap k E c) ≤ 1 := by
  rw [core_arithmetic_eq_lem_5476, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma core_arithmetic_lt_lem_858 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    coreArithmeticDef_1854 ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [core_arithmetic_eq_lem_5476, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact core_arithmetic_lt_lem_800 s

private lemma core_arithmetic_le_lem_5570 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : coreArithmeticDef_1854 ψ x ≤ 1 := by
  set w := coreArithmeticDef_1854 ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (core_arithmetic_le_lem_4256 ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma core_arithmetic_eq_lem_15532 (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (core_arithmetic_le_lem_5570 ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : coreArithmeticDef_1854 ψ z < 1 := core_arithmetic_lt_lem_858 ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  have h_step_hyp_21172 : z ≠ 0 := sub_ne_zero.2 (Ne.symm coeff_ne_zero_of_val_lem)
  have hinv : coreArithmeticDef_1854 ψ z⁻¹ ≤ 1 :=
    core_arithmetic_le_lem_5570 ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((coreArithmeticDef_1854 ψ).val_lt_one_iff h_step_hyp_21172).1 hz).not_ge hinv

theorem core_arithmetic_eq_lem_21512 : ValStruct6 := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (coreArithmeticDef_1854 ψ)
  refine ⟨fun x hx => core_arithmetic_eq_lem_15532 ψ hx,
    (coreArithmeticDef_1854 ψ).valuationSubring,
    ⟨core_arithmetic_le_lem_4256 ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (core_arithmetic_lt_lem_858 ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (core_arithmetic_lt_lem_858 ψ hs.symm)⟩

end Corollaries.AbelianHeightsNs378
