import Proofs.Scheme.SchemeIntermediateFieldNumberField34

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs3218
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem le {O : ValuationSubring L} {d : Derivation K L L} {κ a a' : L} (aux_sym_5270 : κ ≠ 0)
    (h : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (ha : O.valuation (d a) = O.valuation κ)
    (h' : O.valuation a' < 1) : O.valuation a' ≤ O.valuation a := by
  by_contra n
  rw [not_le] at n
  have p : 0 < O.valuation a' := zero_le.trans_lt n
  have a0 : a' ≠ 0 := fun e => by simp [e] at p
  have aux_sym_8905 : 0 < O.valuation κ := (Valuation.pos_iff _).2 aux_sym_5270
  have hw : O.valuation (a / a') < 1 := by rwa [map_div₀, div_lt_one₀ p]
  have small : ∀ x y : L, O.valuation x < 1 → O.valuation y < 1 → O.valuation (x • d y) < O.valuation κ := by
    intro x y hx hy
    rw [smul_eq_mul, map_mul]
    exact (mul_le_mul_right (h y ((O.valuation_le_one_iff y).1 hy.le)) _).trans_lt (mul_lt_of_lt_one_left aux_sym_8905 hx)
  have e : d a = a' • d (a / a') + (a / a') • d a' := by rw [← d.leibniz, mul_div_cancel₀ _ a0]
  exact (e ▸ ha).not_lt (Valuation.map_add_lt _ (small _ _ h' hw) (small _ _ hw h'))

theorem aux_sym_1626 {O : ValuationSubring L} {d : Derivation K L L} {κ κ' a a' : L} (aux_sym_5270 : κ / a ≠ 0) (m : a ∈ O) (m' : a' ∈ O)
    (h₁ : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) (h₂ : ∃ f ∈ O, O.valuation (d f) = O.valuation κ)
    (h₃ : O.valuation a < 1 → O.valuation (d a) = O.valuation κ)
    (h₁' : ∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ') (h₂' : ∃ f ∈ O, O.valuation (d f) = O.valuation κ')
    (h₃' : O.valuation a' < 1 → O.valuation (d a') = O.valuation κ') (i : O.valuation a < 1 ↔ O.valuation a' < 1) :
    O.valuation (κ / a) = O.valuation (κ' / a') := by
  obtain ⟨f, hf, e⟩ := h₂
  obtain ⟨f', hf', e'⟩ := h₂'
  have aux_sym_6527 : O.valuation κ = O.valuation κ' := le_antisymm (e ▸ h₁' f hf) (e' ▸ h₁ f' hf')
  have aux_sym_5336 := (div_ne_zero_iff.1 aux_sym_5270).1
  rw [map_div₀, map_div₀, aux_sym_6527]
  congr 1
  by_cases c : O.valuation a < 1
  · exact le_antisymm (le aux_sym_5336 h₁ ((h₃' (i.1 c)).trans aux_sym_6527.symm) c) (le aux_sym_5336 h₁ (h₃ c) (i.1 c))
  · rw [((O.valuation_le_one_iff a).2 m).antisymm (not_lt.1 c),
      ((O.valuation_le_one_iff a').2 m').antisymm (not_lt.1 (mt i.2 c))]

theorem derivation_aux_2 [CharZero K] (C : AuxNs2369 K) : ∃ d : Derivation K C.field C.field, d ≠ 0 := by
  obtain ⟨-, ⟨t, ht⟩, h⟩ := aux_sym_6007.aux_sym_6575 K C.field (aux_sym_6007.aux_sym_9771 K C).1
  have n : D K C.field t ≠ 0 := fun e => one_ne_zero (α := C.field) ((h t ht).1 (by simp [e]))
  rw [Ne, ← Module.forall_dual_apply_eq_zero_iff C.field, not_forall] at n
  obtain ⟨l, hl⟩ := n
  exact ⟨LinearMap.compDer l (D K C.field), fun e => hl (Derivation.congr_fun e t)⟩

theorem aux_sym_82 {E : Type} [Field E] {σ : E →+* K} {n : ℕ} {a : Fin n → E} (h : σ ∘ a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h (funext fun _ => map_zero σ)

end AuxNs3218
open AuxNs3218

theorem aux_lem_5131 (h : AuxStruct165) : aux_sym_340 := by
  intro Φ Φ' g m _
  obtain ⟨N, hN⟩ := h.fld_663 Φ Φ'
  obtain ⟨c, hc⟩ := h.fld_2692 Φ.k Φ'.k N Φ.pos Φ'.pos
  refine ⟨c, fun F _ _ P w w' _ hw hw' => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨⟨C, p, hp⟩, -⟩ := aux_sym_6007.aux_sym_9413 F K P.C
  obtain ⟨x, hx⟩ : ∃ x : C.AuxStruct13, p x.aux_decl_415 = P.x.aux_decl_415 := ⟨_, AuxNs1681.eq_of_scheme_alg_hom_lem_5 hp P.x⟩
  obtain ⟨t, i, hi, aux_sym_5944, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.fld_2076 Φ m F K P w C p x hw hp hx
  obtain ⟨t', i', hi', hZ', E', _, _, σ', a', b', ha', hb', rfl⟩ := h.fld_2076 Φ' m F K P w' C p x hw' hp hx
  obtain ⟨d, hd⟩ := derivation_aux_2 C
  have off : x.aux_decl_415 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  obtain ⟨S, hq, hS⟩ := h.fld_2751 Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (aux_sym_5944 ▸ e))
  obtain ⟨S', hq', hS'⟩ := h.fld_2751 Φ' K ⟨C, t', i', hi'⟩ x d hd (fun e => off (hZ' ▸ e))
  have both : ∀ O : ValuationSubring C.field, Over K O → S.Le S' O ∧ S'.Le S O := fun O hO => by
    obtain ⟨-, e, he⟩ := aux_sym_6007.aux_sym_9771 K C
    obtain ⟨z, hz⟩ := e.surjective ⟨O, hO⟩
    have hz' : O.toSubring = aux_sym_5398 z := by rw [← (he z).1, hz]
    obtain ⟨κ, α, m₁, s, h₁, h₂, h₃, h₄⟩ := hS z O hz'
    obtain ⟨κ', α', m₁', s', h₁', h₂', h₃', h_step_31931⟩ := hS' z O hz'
    have e := aux_sym_1626 s.1 m₁ m₁' h₁ h₂ h₃ h₁' h₂' h₃' (h₄.trans ((Set.ext_iff.1 (aux_sym_5944.trans hZ'.symm) z).trans h_step_31931.symm))
    exact ⟨((h.fld_1536 _ O _ _ _ _ _ _ Φ.pos S.fld_781 s).2 _ _ _ _ _ _ Φ'.pos S'.fld_781 s').2 e.le,
      ((h.fld_1536 _ O _ _ _ _ _ _ Φ'.pos S'.fld_781 s').2 _ _ _ _ _ _ Φ.pos S.fld_781 s).2 e.ge⟩
  have all := hN K C.field d S S' (hq ▸ (AuxNs6699 aux_sym_6007 _ K ⟨C, t, i, hi⟩).1.2.1)
    (hq' ▸ (AuxNs6699 aux_sym_6007 _ K ⟨C, t', i', hi'⟩).1.2.1) fun O hO => (both O hO).1
  obtain ⟨e, he⟩ := aux_sym_6007.aux_sym_10606 K C
  obtain ⟨r₁, r₂⟩ := h.fld_1810 Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (he x) ha hb
  obtain ⟨r₃, r₄⟩ := h.fld_1810 Φ' K ⟨C, t', i', hi'⟩ x d S' _ _ _ hq' (he x) ha' hb'
  obtain ⟨l, aux_sym_7933, hl⟩ := h.fld_2509 K C.field _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ (e x).2 r₁ r₂ r₃ r₄ (both _ (e x).2.1).1
    (both _ (e x).2.1).2 all
  exact hc K E E' σ σ' _ _ _ _ a b a' b' l (aux_sym_82 ha.1) (aux_sym_82 hb.1) (aux_sym_82 ha'.1) (aux_sym_82 hb'.1) aux_sym_7933 hl

end aux_sym_5167.AuxNs99.aux_sym_5586
