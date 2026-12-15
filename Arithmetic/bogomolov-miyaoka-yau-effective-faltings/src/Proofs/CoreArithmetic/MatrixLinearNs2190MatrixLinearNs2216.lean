import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2190
open ArtinGaloisNs1868.V IsLocalRing Module
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}
  {d : Derivation K L L} {C : CoreArithmeticNs1746 K L} {f η : L}

variable (W Q d C f η) in
structure MatrixLinearNs2216 : Prop where
  core_arithmetic_prop_of_prime_lem_8 : ∃ ν : ArtinGaloisNs3152 W f Q, ν.ConvexMeasureAlgebraNs ∧
    ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 2 * V.g - 1 + ν.convexMeasureDef_14 V ≤ (val_iff_lem_160 (ResidueField W) (V.zmodZmodDef f))⁻.degree
  ne : η ≠ 0
  div : val_iff_lem_160 K η + 16 • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)) = 2 • (val_iff_lem_160 K f)⁻
  unit : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, V.V.valuation (η / d f ^ 16) = 1

theorem val_eq_lem {U : ValuationSubring L} {x : L} (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  have := (U.valuation_le_one_iff _).2 h'
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h0)] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 h) this

theorem val_eq_lem_370 {U : ValuationSubring L} {x : L} (h : ConvexMeasureNs1152 K U x) : U.valuation x = 1 :=
  le_antisymm ((U.valuation_le_one_iff _).2 h.1) (by simpa using h.2 0)

theorem core_arithmetic_eq_lem_5568 {f' : L} {ν : ArtinGaloisNs3152 W f Q} {ν' : ArtinGaloisNs3152 W f' Q} (h : ν'.N = ν.N) (h' : ν'.core_arithmetic_eq_lem_14220 = ν.core_arithmetic_eq_lem_14220)
    (V : Comp2 L W) : ν'.convexMeasureDef_14 V = ν.convexMeasureDef_14 V ∧ ν'.mvpolyPolyDef_276 V = ν.mvpolyPolyDef_276 V := by
  simp only [ArtinGaloisNs3152.mvpolyPolyDef_276, ArtinGaloisNs3152.convexMeasureDef_14, h, h', and_self]

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] (h : CoreArithmeticStruct278) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem val_eq_lem_16 (hd : d ≠ 0) (V : Comp2 L W) {x y : L} (hx : ConvexMeasureNs1152 K V.V x) (hy : ConvexMeasureNs1152 K V.V y) :
    V.V.valuation (d x / d y) = 1 := by
  obtain ⟨x0, -, _, -, a⟩ := h.derive K L W hW d hd V x hx
  obtain ⟨sumDef_200, -, _, -, b⟩ := h.derive K L W hW d hd V y hy
  exact val_eq_lem (div_ne_zero x0 sumDef_200) (b x hx.1).1 (by rw [inv_div]; exact (a y hy.1).1)

theorem finrank_exists_of_submodule_lem_16 (hQ : Function.Injective Q) (hg : 2 < 2 * genus K L + m) :
    ∃ (f : L) (ν : ArtinGaloisNs3152 W f Q), ν.IsStable := by
  obtain ⟨f, ⟨ν⟩⟩ := h.val_fld_4948 K L W hW m Q hQ
  induction e : (tot_deg_sum_prod_exists_lem W f).ncard using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases c : ν.IsStable
    · exact ⟨f, ν, c⟩
    · obtain ⟨f', ⟨ν'⟩, lt⟩ := h.contract K L W hW f m Q ν hg c
      exact ih _ (e ▸ lt) f' ν' rfl

theorem core_arithmetic_exists_lem_644 (ν : ArtinGaloisNs3152 W f Q) (hν : ν.IsStable) : ∃ (f : L) (ν : ArtinGaloisNs3152 W f Q), ν.IsStable ∧ ν.ConvexMeasureAlgebraNs := by
  obtain ⟨-, ⟨c, -, -, hc⟩, absDef_436⟩ := h.sections K L W hW f ν.tr
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨n, hn⟩ := ((h.closure K L W hW f ν.tr).1.image fun V => 2 * V.g + 2 * ν.mvpolyPolyDef_276 V + 2).bddAbove
  obtain ⟨c', -, -, hc'⟩ := absDef_436 c c |n|
  obtain ⟨_, f', ν', -, e, e₁, e₂, t, -⟩ := h.poly_exists_lem_16 K L W hW f m Q ν c' fun V hf => by
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    have := separable_exists_lem_6 tr
    have p : (1 : ℤ) ≤ (c.E V).degree := by
      rw [hc V hf, finrank_deg_eq_lem_2 tr]; exact_mod_cast finrank_pos
    have := hn ⟨V, hf, rfl⟩
    rw [hc', map_add, map_zsmul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left p (abs_nonneg n)
    have := le_abs_self n
    dsimp only at *
    omega
  exact ⟨f', ν', fun V hf => by rw [(core_arithmetic_eq_lem_5568 e₁ e₂ V).2]; exact hν V (e ▸ hf), t⟩

theorem core_arithmetic_exists_lem_470 (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (ν : ArtinGaloisNs3152 W f Q) (hν : ν.IsStable) (ht : ν.ConvexMeasureAlgebraNs) :
    ∃ f η, MatrixLinearNs2216 W Q d C f η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ tot_deg_sum_prod_exists_lem W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.mvpolyPolyDef_276 V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.poly_exists_lem_16 K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, h_step_hyp_53970⟩ := (h.closure K L W hW f ν.tr).2.1
  have val_fld_3528 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ h_step_hyp_53970).1
  have d0 := schemes_curves_ne_zero_lem_158 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, ⟨ν', t, fun V hf => ?_⟩, by simp [val_fld_3528, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.convexMeasureDef_14 V ≤ ν.mvpolyPolyDef_276 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (core_arithmetic_eq_lem_5568 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, witt_subspace_ne_zero_lem_262 (mul_ne_zero val_fld_3528 val_fld_3528) (pow_ne_zero _ d0), witt_subspace_ne_zero_lem_262 val_fld_3528 val_fld_3528, ← zpow_natCast, artin_galois_iff_lem_230]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, val_eq_lem_16 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem MatrixLinearNs2216.core_arithmetic_eq_lem_90 (hd : d ≠ 0) (hC : SchemesCurvesNs732 d C) (H : MatrixLinearNs2216 W Q d C f η) : MatrixLinearNs2216 W Q d C f⁻¹ (η * f ^ 2) := by
  obtain ⟨ν, t, deg⟩ := H.core_arithmetic_prop_of_prime_lem_8
  obtain ⟨⟨ν', e₁, e₂, t'⟩, -⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν t d C hd hC
  have e := (h.closure K L W hW f ν.tr).2.2.1
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  refine ⟨⟨ν', t', fun V hf => ?_⟩, mul_ne_zero H.ne (pow_ne_zero _ linear_recurrence_eq_lem_96), ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := (hV V).1
    have tr := ((hV V).2.2.1 f).1 hf
    rw [(core_arithmetic_eq_lem_5568 e₁ e₂ V).1, V.core_arithmetic_ne_zero_lem_542 (val_eq_lem_370 hf), ← zpow_neg_one, artin_galois_iff_lem_230, neg_one_zsmul, negPart_neg,
      finrank_deg_eq_lem_6 tr, ← finrank_deg_eq_lem_2 tr]
    exact deg V hf
  · rw [witt_subspace_ne_zero_lem_262 H.ne (pow_ne_zero _ linear_recurrence_eq_lem_96), add_right_comm, H.div, ← zpow_neg_one, ← zpow_natCast, artin_galois_iff_lem_230, artin_galois_iff_lem_230,
      neg_one_zsmul, negPart_neg, eq_add_of_sub_eq (posPart_sub_negPart (val_iff_lem_160 K f))]
    module
  · have hf' : V ∈ tot_deg_sum_prod_exists_lem W f := e ▸ hf
    have d0 := schemes_curves_ne_zero_lem_158 hd ν.tr
    have : η * f ^ 2 / d f⁻¹ ^ 16 = η / d f ^ 16 * f ^ 2 * (d f / d f⁻¹) ^ 16 := by
      rw [div_pow]; field_simp
    rw [this, map_mul, map_mul, map_pow, map_pow, H.unit V hf', val_eq_lem_370 hf', val_eq_lem_16 h hW hd V hf' hf]
    simp

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2190
