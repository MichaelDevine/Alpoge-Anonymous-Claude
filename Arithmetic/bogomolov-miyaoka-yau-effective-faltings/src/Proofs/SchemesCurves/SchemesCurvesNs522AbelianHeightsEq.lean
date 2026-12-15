import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

theorem abelian_heights_eq_lem_896 (h : WittSubspaceStruct58) : MatrixLinearNs1690 := by
  intro K L _ _ _ _ _ _ Φ Φ' d S S' hO U hU
  let W : ValuationSubring K := U.comap (algebraMap K L)
  have matrixLinearDef_184 : WittSubspaceWeightNs2 W U := fun _ => Iff.rfl
  have rat : ∀ V : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ V) → WittSubspaceNs42 V := fun V hV q => by
    rw [← map_ratCast (algebraMap K L)]
    exact hV _ ((matrixLinearDef_184 _).1 (by rw [map_ratCast]; exact hU q))
  have hW : WittSubspaceNs42 W := fun q => (matrixLinearDef_184 _).1 (by rw [map_ratCast]; exact hU q)
  obtain ⟨j, hj, η, γ, h_eq_hyp_4692, eη, up⟩ := h.val_fld_4242 K L Φ d S W U hW matrixLinearDef_184
  obtain ⟨s, γ', sU, ⟨x₀, m₀, d₀⟩, low⟩ := h.val_fld_1886 K L Φ' d S' U hU
  have le : ∀ V a a', S.PolynomialRingsNs10 V a → S'.PolynomialRingsNs10 V a' → (S.Le S' V ↔ V.valuation a ≤ V.valuation a') :=
    fun V a a' p p' => (h.val_fld_3456 L V _ _ _ _ _ a Φ.pos S.val_fld_1772 p).2 _ _ _ _ _ a' Φ'.pos S'.val_fld_1772 p'
  have n' : γ' ≠ 0 := (low U hU sU).1.1
  have mem : ∀ V : ValuationSubring L, η / γ' ^ j ∈ V ↔ V.valuation η ≤ V.valuation γ' ^ j := fun V => by
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using n')) _)]
  rw [le U γ γ' h_eq_hyp_4692 (low U hU sU).1, ← pow_le_pow_iff_left₀ zero_le zero_le hj.ne', ← eη, ← mem]
  refine h.val_fld_3486 K L W hW U s _ matrixLinearDef_184 sU ⟨x₀, m₀, fun a => d₀ ?_⟩ (fun O o schemesCurvesDef_228 => ?_) fun V sV x m mv => ?_
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x₀
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible a.isIntegral))
    exact d.map_algebraMap c
  · obtain ⟨a, polynomialRingsDef_692, la⟩ := up O fun a _ => o a
    exact (mem O).2 (la.trans (pow_le_pow_left₀ zero_le
      ((le O a γ' polynomialRingsDef_692 (low O (rat O fun a _ => o a) schemesCurvesDef_228).1).1 (hO O o)) j))
  · have c : ∀ a ∈ W, algebraMap K L a ∈ V.V := fun a => (V.above a).2
    obtain ⟨a, polynomialRingsDef_692, la⟩ := up V.V c
    obtain ⟨b, v, artin_galois_le_lem_2234, lb⟩ := h.core_arithmetic_prop_of_prime_coeff_lem K L Φ d S V.V (rat _ c)
    obtain ⟨derivDef_58, val_iff_lem_160, -⟩ := h.derive K L W hW d (fun e => d₀ (by simp [e])) V x mv
    have := (V.V.valuation_le_one_iff _).2 (val_iff_lem_160 v)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using derivDef_58))] at this
    refine (mem _).2 (la.trans (pow_le_pow_left₀ zero_le ?_ j))
    exact ((h.val_fld_3456 L _ _ _ _ _ _ a Φ.pos S.val_fld_1772 polynomialRingsDef_692).1 b artin_galois_le_lem_2234).trans_le
      (lb.trans (this.trans ((low _ (rat _ c) sV).2 x m)))

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
