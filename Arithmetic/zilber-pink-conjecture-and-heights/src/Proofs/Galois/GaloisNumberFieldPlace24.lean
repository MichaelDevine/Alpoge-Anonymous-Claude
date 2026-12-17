import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem of_ideal_lem_60 (m : Ideal (𝓞 K)) : AuxNs6473 K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem AuxNs6473.mul {a b : 𝓞 K} (ha : AuxNs6473 K M m a) (hb : AuxNs6473 K M m b) :
    AuxNs6473 K M m (a * b) := by
  obtain ⟨ha0, aux_sym_4153, h_step_39571⟩ := ha
  obtain ⟨aux_sym_989, hb1, h_step_41952⟩ := hb
  refine ⟨mul_ne_zero ha0 aux_sym_989, ?_, fun v aux_sym_6589 => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ aux_sym_4153) hb1
  · have := mul_pos (h_step_39571 v aux_sym_6589) (h_step_41952 v aux_sym_6589)
    simpa [map_mul] using this

theorem of_ideal_lem_117 (I : Ideal (𝓞 K)) : idealAlgHomDef K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, of_ideal_lem_60 m, of_ideal_lem_60 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem of_ideal_lem_42 {I J : Ideal (𝓞 K)} (h : idealAlgHomDef K M m I J) : idealAlgHomDef K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_54585, h_step_30259, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, h_step_30259, h_step_54585, he.symm⟩

theorem of_ideal_lem_20 {I J L : Ideal (𝓞 K)} (h₁ : idealAlgHomDef K M m I J)
    (h₂ : idealAlgHomDef K M m J L) : idealAlgHomDef K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_54585, h_step_30259, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_step_43568, h_step_36264, aux_sym_7719⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, AuxNs6473.mul ha hc, AuxNs6473.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_step_54585.mul_left h_step_43568, h_step_30259.mul_left h_step_36264, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * I
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C) := by
        rw [he]
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * J) := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * L) := by
        rw [aux_sym_7719]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem of_ideal_lem_5 {I J I' J' : Ideal (𝓞 K)} (h : idealAlgHomDef K M m I J)
    (h' : idealAlgHomDef K M m I' J') : idealAlgHomDef K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_54585, h_step_30259, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_step_43568, h_step_36264, aux_sym_7719⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, AuxNs6473.mul ha hc, AuxNs6473.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_step_54585.mul_left h_step_43568, h_step_30259.mul_left h_step_36264, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, aux_sym_7719]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem of_ideal_lem_66 {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : idealAlgHomDef K M m (I * L) (J * L)) : idealAlgHomDef K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_54585, h_step_30259, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, h_step_54585, h_step_30259, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem ne_of_ideal_lem_3 {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (aux_sym_5952 : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 aux_sym_5952.1, hI.2.mul_left aux_sym_5952.2⟩

theorem ideal_ne_lem_2 (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem ideal_ne_lem_14 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end aux_sym_28

end AuxNs3766

end AuxNs288
