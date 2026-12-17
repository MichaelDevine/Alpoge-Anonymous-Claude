import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.AuxNs5329
open aux_sym_6463.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → aux_sym_360 K L}
  {d : Derivation K L L} {C : aux_sym_4569 K L} {f η : L}

variable (W Q d C f η) in
structure aux_sym_8530 : Prop where
  aux_sym_939 : ∃ ν : AuxNs6813 W f Q, ν.AuxNs627 ∧
    ∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + ν.aux_decl_114 V ≤ (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻.degree
  ne : η ≠ 0
  div : aux_sym_3308 K η + 16 • (C + ∑ j, aux_sym_283 (Q j)) = 2 • (aux_sym_3308 K f)⁻
  unit : ∀ V ∈ aux_decl_481 W f, V.V.valuation (η / d f ^ 16) = 1

theorem aux_lem_65 {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem aux_eq_lem_13486 {U : ValuationSubring L} {x : L} (h : AuxNs3684 K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem aux_eq_lem_3695 {f' : L} {ν : AuxNs6813 W f Q} {ν' : AuxNs6813 W f' Q} (h : ν'.N = ν.N) (h' : ν'.aux_sym_6215 = ν.aux_sym_6215)
    (V : AuxNs5 L W) : ν'.aux_decl_114 V = ν.aux_decl_114 V ∧ ν'.aux_sym_2069 V = ν.aux_sym_2069 V := by
  simp only [AuxNs6813.aux_sym_2069, AuxNs6813.aux_decl_114, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct190) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_eq_lem_635 (hd : d ≠ 0) (V : AuxNs5 L W) {x y : L} (hx : AuxNs3684 K V.V x) (hy : AuxNs3684 K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨aux_sym_3129, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact aux_lem_65 (div_ne_zero x0 aux_sym_3129) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem aux_lem_33086 (hQ : Function.Injective Q) (hg : 2 < 2 * aux_sym_2928 K L + m) :
    ∃ (f : L) (ν : AuxNs6813 W f Q), ν.aux_decl_355 := by
  obtain ⟨f, ⟨ν⟩⟩ := h.fld_2179 K L W hW m Q hQ
  induction e : (aux_decl_481 W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.aux_decl_355
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem aux_exists_lem_253 (ν : AuxNs6813 W f Q) (hν : ν.aux_decl_355) : ∃ (f : L) (ν : AuxNs6813 W f Q), ν.aux_decl_355 ∧ ν.AuxNs627 := by
  obtain ⟨-, ⟨c, -, -, hc⟩, aux_sym_8248⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.aux_sym_2069 V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := aux_sym_8248 c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.aux_sym_5631 K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := aux_lem_9664 tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, finrank_eq_lem_58 tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(aux_eq_lem_3695 e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem aux_exists_lem_196 (hd : d ≠ 0) (hC : AuxNs5102 d C) (ν : AuxNs6813 W f Q) (hν : ν.aux_decl_355) (ht : ν.AuxNs627) :
    ∃ f η, aux_sym_8530 W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.aux_sym_10633 K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ aux_decl_481 W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.aux_sym_2069 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.aux_sym_5631 K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, h_step_47763⟩ := (h.closure K L W hW f ν.tr).2.1
  have aux_sym_5940 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ h_step_47763).1
  have d0 := aux_ne_zero_lem_975 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [aux_sym_5940, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.aux_decl_114 V ≤ ν.aux_sym_2069 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (aux_eq_lem_3695 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, aux_lem_28156 (mul_ne_zero aux_sym_5940 aux_sym_5940) (pow_ne_zero _ d0), aux_lem_28156 aux_sym_5940 aux_sym_5940, ← zpow_natCast, aux_eq_lem_4976]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, aux_eq_lem_635 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem aux_sym_8530.aux_decl_130 (hd : d ≠ 0) (hC : AuxNs5102 d C) (H : aux_sym_8530 W Q d C f η) : aux_sym_8530 W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.aux_sym_939
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.aux_sym_10633 K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have aux_sym_1305 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ aux_sym_1305), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(aux_eq_lem_3695 e₁ e₂ V).1, V.aux_eq_lem_11444 (aux_eq_lem_13486 hf), ← zpow_neg_one, aux_eq_lem_4976, neg_one_zsmul, negPart_neg,
      finrank_eq_lem_89 tr, ← finrank_eq_lem_58 tr]
    exact deg V hf
  · rw [aux_lem_28156 H.ne (pow_ne_zero _ aux_sym_1305), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, aux_eq_lem_4976, aux_eq_lem_4976,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (aux_sym_3308 K f))]
    module
  · have hf' : V ∈ aux_decl_481 W f := e ▸ hf
    have d0 := aux_ne_zero_lem_975 hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', aux_eq_lem_13486 hf', aux_eq_lem_635 h hW hd V hf' hf]
    simp

end aux_sym_5167.AuxNs99.AuxNs5329
