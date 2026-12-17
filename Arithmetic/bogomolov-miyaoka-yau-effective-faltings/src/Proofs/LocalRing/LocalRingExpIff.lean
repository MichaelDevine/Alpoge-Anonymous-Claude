import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2651
open aux_sym_6463.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K}

theorem aux_lem_7380 (h : AuxStruct175) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : AuxNs364 L W) :
    AuxNs4698 W b.ring ∧ ∀ x, ¬ AuxNs3684 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem aux_sym_112 (h : AuxStruct175) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : AuxNs4263 W f) {x₀ x₁ : L} (h₀ : x₀ ∈ aux_sym_2217 c.D) (h₁ : x₁ ∈ aux_sym_2217 c.D) (m₀ : ∀ V ∈ aux_decl_481 W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ aux_decl_481 W f, x₁ ∈ V.V) (aux_sym_7924 : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f →
      b.2.1 (b.1.aux_sym_27 x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.aux_sym_27 x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : AuxNs4698 W U) (hm : ¬ AuxNs3684 K U f) :
    x₀ / c.t (aux_decl_367 W f U) ∈ aux_decl_367 W f U ∧ x₁ / c.t (aux_decl_367 W f U) ∈ aux_decl_367 W f U ∧
      ((x₀ / c.t (aux_decl_367 W f U))⁻¹ ∈ aux_decl_367 W f U ∨ (x₁ / c.t (aux_decl_367 W f U))⁻¹ ∈ aux_decl_367 W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.fld_1107 K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨h_step_37978, hB⟩ := aux_lem_7380 h hW b
  have key : ∀ x, x ∈ aux_sym_2217 c.D → (∀ V ∈ aux_decl_481 W f, x ∈ V.V) →
      b.2.1 (b.1.aux_sym_27 x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.aux_decl_367 f))⁻¹ ∈ b.aux_decl_367 f := by
    intro x hx aux_sym_4537 ex
    have mem : x / c.t (b.aux_decl_367 f) ∈ b.aux_decl_367 f := by rw [hb]; exact (s2 x hx aux_sym_4537).1 U hU hm
    obtain ⟨-, -, aux_sym_10146, aux_sym_10046, -⟩ := (h.fld_2605 K L W hW f hf) b.ring h_step_37978
    refine aux_sym_10046 _ mem ?_
    have hu := c.unit b hb1
    have aux_sym_2396 : b.1.aux_sym_27 (c.t (b.aux_decl_367 f)) ≠ 0 := b.1.aux_iff_lem_786.2 hu
    have aux_sym_3879 : b.2.1 (b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.aux_eq_lem_12141 aux_sym_2396, c.closed b hb1]
    have r : b.1.aux_sym_27 (x / c.t (b.aux_decl_367 f)) = b.1.aux_sym_27 x / b.1.aux_sym_27 (c.t (b.aux_decl_367 f)) := b.1.aux_eq_lem_15086 (aux_sym_4537 _ hb1) hu
    have v1 : b.2.1 (b.1.aux_sym_27 (x / c.t (b.aux_decl_367 f))) = 1 := by
      rw [r, map_div₀, ex, aux_sym_3879, div_self WithZero.exp_ne_zero]
    have aux_sym_580 : ¬ b.ring.valuation (x / c.t (b.aux_decl_367 f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (aux_sym_10146 mem)) (not_lt.1 aux_sym_580)
  rcases aux_sym_7924 b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem aux_eq_lem_9068 (h : AuxStruct175) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → f' ∈ aux_decl_367 W f U ∨ f'⁻¹ ∈ aux_decl_367 W f U)
    (aux_sym_6589 : ∀ V ∈ aux_decl_481 W f, AuxNs3684 K V.V f') : aux_decl_481 W f' = aux_decl_481 W f := by
  ext V
  refine ⟨fun hV => ?_, aux_sym_6589 V⟩
  by_contra hn
  have aux_sym_6317 := ((h.fld_2605 K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ aux_decl_367 W f V.V, ¬ AuxNs3684 K V.V x := fun x hx h_step_54988 => by
    obtain ⟨a, -, ha⟩ := aux_sym_6317 x hx
    exact not_le.2 ha (h_step_54988.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ aux_decl_481 W f'⁻¹ by rw [this]; exact hV)

theorem aux_eq_lem_9338 (h : AuxStruct175) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → f' ∈ aux_decl_367 W f U ∨ f'⁻¹ ∈ aux_decl_367 W f U)
    {U U' : ValuationSubring L} (hU : AuxNs4698 W U) (hm : ¬ AuxNs3684 K U f) (hU' : AuxNs4698 W U')
    (e : aux_decl_367 W f U = aux_decl_367 W f U') : aux_decl_367 W f' U = aux_decl_367 W f' U' :=
  (((h.fld_2605 K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : AuxStruct175) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L}
    (ν : AuxNs6813 W f Q) (hf' : Transcendental K f') (hc : aux_decl_481 W f' = aux_decl_481 W f)
    (hl : ∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → f' ∈ aux_decl_367 W f U ∨ f'⁻¹ ∈ aux_decl_367 W f U) : AuxNs6813 W f' Q where
  N := ν.N
  aux_sym_6215 := ν.aux_sym_6215
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  fld_797 j := hc ▸ ν.fld_797 j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, aux_eq_lem_9338 h hW ν.tr hf' hl (aux_lem_7380 h hW b').1 ((aux_lem_7380 h hW b').2 f).1
      (aux_lem_7380 h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := aux_eq_lem_9338 h hW ν.tr hf' hl (aux_lem_7380 h hW _).1 ((aux_lem_7380 h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end aux_sym_5167.AuxNs99.AuxNs2651
