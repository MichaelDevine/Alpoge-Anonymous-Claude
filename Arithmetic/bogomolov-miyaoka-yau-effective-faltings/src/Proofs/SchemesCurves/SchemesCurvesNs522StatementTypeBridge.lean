import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

namespace CoreArithmeticNs1900
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (linear_recurrence_eq_lem_476 : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have core_arithmetic_ne_zero_lem_632 : 0 < O.valuation κ := (Valuation.pos_iff _).2 linear_recurrence_eq_lem_476
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left core_arithmetic_ne_zero_lem_632 hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem statement_type_bridge {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (linear_recurrence_eq_lem_476 : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have mvpolyPolyDef_862 : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have linear_recurrence_eq_lem_486 := (div_ne_zero_iff.1 linear_recurrence_eq_lem_476).1
  rw [map_div₀, map_div₀, mvpolyPolyDef_862]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le linear_recurrence_eq_lem_486 h₁ ((h₃' (i.1 c)).trans mvpolyPolyDef_862.symm) c) (le linear_recurrence_eq_lem_486 h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem matrixLinearDef_750 [CharZero K] (C : SmoothCurve K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := core_arithmetic_eq_lem_13762.val_fld_3932 K C.field (core_arithmetic_eq_lem_13762.val_fld_5968 K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem matrix_linear_ne_zero_of_matrix_lem_2 {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end CoreArithmeticNs1900
open CoreArithmeticNs1900

theorem polynomial_rings_eq_lem_1062 (h : WittSubspaceStruct142) : TensorLiouvilleTellNs := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.val_fld_1448 Φ Φ'
  obtain ⟨c, hc⟩ := h.val_fld_6072 Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_21906 F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.CoreArithmeticNs62, p x.polynomial_rings_prop_lem_22 = P.x.polynomial_rings_prop_lem_22 := ⟨_, SchemesCurvesNs240.schemes_curves_eq_lem_2812 hp P.x⟩
  obtain ⟨t, i, hi, IsConvexMeasureExistsPred82, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.val_fld_4738 Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.val_fld_4738 Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := matrixLinearDef_750 C
  have off : x.polynomial_rings_prop_lem_22 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.val_fld_6218 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (IsConvexMeasureExistsPred82 ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.val_fld_6218 Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := core_arithmetic_eq_lem_13762.val_fld_5968 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = localRing z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', h_step_hyp_36200⟩ := hS' z O hz'
    have e := statement_type_bridge s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (IsConvexMeasureExistsPred82.trans hZ'.symm) z).trans h_step_hyp_36200.symm))
    exact ⟨((h.val_fld_3456 _ O _ _ _ _ _ _ Φ.pos S.val_fld_1772 s).2 _ _ _ _ _ _ Φ'.pos S'.val_fld_1772 s').2 e.le,
      ((h.val_fld_3456 _ O _ _ _ _ _ _ Φ'.pos S'.val_fld_1772 s').2 _ _ _ _ _ _ Φ.pos S.val_fld_1772 s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (ArtinGaloisNs3082 core_arithmetic_eq_lem_13762 _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (ArtinGaloisNs3082 core_arithmetic_eq_lem_13762 _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_24812 K C
  obtain ⟨r₁, r₂⟩ := h.val_fld_4098 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.val_fld_4098 Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, convexMeasureDef_642, hl⟩ := h.val_fld_5696 K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (matrix_linear_ne_zero_of_matrix_lem_2 ha.1) (matrix_linear_ne_zero_of_matrix_lem_2 hb.1) (matrix_linear_ne_zero_of_matrix_lem_2 ha'.1) (matrix_linear_ne_zero_of_matrix_lem_2 hb'.1) convexMeasureDef_642 hl

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
