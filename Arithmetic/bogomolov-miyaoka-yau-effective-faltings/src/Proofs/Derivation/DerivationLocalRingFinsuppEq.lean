import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe2
import Proofs.Valuation.ValuationDerivationLocalRingDefs

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing AuxNs5329 AuxNs1801
open scoped Classical
namespace DerivationLocalRingNs2
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → aux_sym_360 K L}
  {d : Derivation K L L} {C : aux_sym_4569 K L} {f η h_step_565 : L}
  [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] (h : AuxStruct190) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem aux_eq_lem_6136 (hd : d ≠ 0) (hC : AuxNs5102 d C) (ν : AuxNs6813 W f Q) (hν : ν.aux_decl_355) (ht : ν.AuxNs627) :
    ∃ f' η, aux_decl_481 W f' = aux_decl_481 W f ∧ aux_sym_8530 W Q d C f' η := by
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
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [aux_sym_5940, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.aux_decl_114 V ≤ ν.aux_sym_2069 V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (aux_eq_lem_3695 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, aux_lem_28156 (mul_ne_zero aux_sym_5940 aux_sym_5940) (pow_ne_zero _ d0), aux_lem_28156 aux_sym_5940 aux_sym_5940, ← zpow_natCast, aux_eq_lem_4976]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, aux_eq_lem_635 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem mem_of_sum_lem_3 (hd : d ≠ 0) (hC : AuxNs5102 d C) (H : aux_sym_8530 W Q d C f h_step_565) (hη : η ∈ aux_sym_2217 (16 • (C + ∑ j, aux_sym_283 (Q j))))
    (hV : ∀ V ∈ aux_decl_481 W f, ∀ t, AuxNs3684 K V.V t → η / d t ^ 16 ∈ V.V) (V : AuxNs5 L W) (hf : f ∈ V.V) {t : L}
    (ht : AuxNs3684 K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : AuxNs3684 K V.V f
  · exact hV V c t ht
  obtain ⟨ν, aux_sym_939, -⟩ := H.aux_sym_939
  have ord : ∀ P : aux_sym_360 K L, P.1 f ≤ 1 → P.aux_sym_61 h_step_565 = -(16 • (C + ∑ j, aux_sym_283 (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, aux_eq_lem_1001, Finsupp.smul_apply 2, show (aux_sym_3308 K f)⁻ P = (aux_sym_3308 K f P)⁻ from rfl, aux_eq_lem_1001,
      negPart_eq_zero.2 ((P.aux_lem_29087 f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.aux_sym_10633 K L W hW f m Q ν aux_sym_939 d C hd hC).2.2 16 h_step_565 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (aux_ne_zero_lem_975 hd ν.tr)
  have q : η / h_step_565 ∈ V.V := aux_lem_18066 V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.aux_eq_lem_12141 H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := aux_sym_5507 g (h.aux_sym_452 K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, aux_sym_8753⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ aux_sym_8753] at this

end DerivationLocalRingNs2
open DerivationLocalRingNs2

theorem aux_lem_11717 (h : AuxStruct62) : AuxNs4949.AuxNs366 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : AuxStruct190 := h.toAuxStruct190
  obtain ⟨φ, h_step_565, e, H⟩ := aux_eq_lem_6136 g hW hd hC ν hs ht
  have hV' : ∀ V ∈ aux_decl_481 W φ, ∀ t, AuxNs3684 K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (aux_eq_lem_635 g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (aux_ne_zero_lem_975 hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact mem_of_sum_lem_3 g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.aux_sym_939
    exact mem_of_sum_lem_3 g hW hd hC (H.aux_decl_130 g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end aux_sym_5167.AuxNs99.AuxNs4949
