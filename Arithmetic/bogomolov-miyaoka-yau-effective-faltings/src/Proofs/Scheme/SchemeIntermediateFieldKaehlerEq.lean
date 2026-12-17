import Proofs.Scheme.SchemeIntermediateFieldNumberField34
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace SchemeIntermediateFieldNs9
open SchemeIntermediateFieldNs6

theorem aux_sym_288 {Φ : AuxStruct308} {y : Φ.X} (h : Φ.auxDef_118 y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ aux_sym_5398 y ∧ AuxNs564 y Φ.s u ∧ AuxNs564 y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, aux_sym_2519⟩ := h
  obtain ⟨u, u1, aux_sym_8753, j, aux_sym_10939⟩ := Φ.presentation y
  have aux_sym_1959 := ((AuxNs2287 aux_sym_6007 Φ.toAuxStruct323).2.2 _).2.2 h'
  have un := aux_lem_9223 aux_sym_2519 aux_sym_1959
  have up : AuxNs5534 y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.aux_decl_95 y ^ Φ.k * Φ.r j) := fun j => by
    have := aux_sym_1959.1
    simp only [AuxStruct323.aux_decl_95, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (aux_sym_8753 j), j, eq j ▸ aux_lem_9223 up aux_sym_10939⟩

end SchemeIntermediateFieldNs9

open SchemeIntermediateFieldNs6 in
theorem aux_lem_17298 (_ : AuxStruct99) : AuxNs279 := by
  intro K Ω _ _ _ _ Φ δ S L d μ aux_sym_6589 hd
  obtain ⟨aux_sym_2, fa⟩ := aux_lem_4113 aux_sym_6007 L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, aux_sym_6589 v⟩, rfl⟩
  obtain ⟨un, aux_sym_2124⟩ := (aux_sym_6007.fld_782 _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un aux_sym_2124
  have up : ∀ {f z}, algHomDef_4 q f z → algHomDef_4 S.q f z := fun v => (aux_sym_2124 _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, aux_sym_8407, j, aux_sym_6691⟩ := SchemeIntermediateFieldNs9.aux_sym_288 (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (aux_sym_8407 i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (aux_iff_lem_6 (ha i)).2 a2
  have aux_sym_3389 : (b j : Ω) ≠ 0 := by simpa using (aux_iff_lem_6 (hb j)).2 aux_sym_6691
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.fld_1149
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => aux_sym_3389 (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end aux_sym_5167.AuxNs99.aux_sym_5586
