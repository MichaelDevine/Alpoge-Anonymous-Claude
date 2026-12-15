import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem artin_galois_eq_of_ideal_lem_44 (m : Ideal (𝓞 K)) : ArtinGaloisNs2962 K M m 1 := by
  refine ⟨one_ne_zero, by simp, fun v _ => ?_⟩
  simp

theorem ArtinGaloisNs2962.mul {a b : 𝓞 K} (ha : ArtinGaloisNs2962 K M m a) (hb : ArtinGaloisNs2962 K M m b) :
    ArtinGaloisNs2962 K M m (a * b) := by
  obtain ⟨ha0, polynomial_rings_lt_lem_106, h_card_lt_hyp_24⟩ := ha
  obtain ⟨polynomial_rings_eq_lem_496, hb1, h_lt_hyp_1746⟩ := hb
  refine ⟨mul_ne_zero ha0 polynomial_rings_eq_lem_496, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ polynomial_rings_lt_lem_106) hb1
  · have := mul_pos (h_card_lt_hyp_24 v core_arithmetic_eq_lem_15176) (h_lt_hyp_1746 v core_arithmetic_eq_lem_15176)
    simpa [map_mul] using this

theorem ideal_coprime_lt_lem (I : Ideal (𝓞 K)) : IsIdealCoprimeIdealExistsPred K M m I I := by
  refine ⟨1, 1, ⊤, ⊤, artin_galois_eq_of_ideal_lem_44 m, artin_galois_eq_of_ideal_lem_44 m, top_ne_bot, top_ne_bot, ?_, ?_, rfl⟩ <;>
  · rw [← Ideal.one_eq_top]; exact isCoprime_one_left

theorem artin_galois_eq_of_ideal_lem_36 {I J : Ideal (𝓞 K)} (h : IsIdealCoprimeIdealExistsPred K M m I J) : IsIdealCoprimeIdealExistsPred K M m J I := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_61688, h_eq_hyp_5226, he⟩ := h
  exact ⟨b, a, B, A, hb, ha, hB, hA, h_eq_hyp_5226, h_step_hyp_61688, he.symm⟩

theorem artin_galois_prop_of_ideal_lem_12 {I J L : Ideal (𝓞 K)} (h₁ : IsIdealCoprimeIdealExistsPred K M m I J)
    (h₂ : IsIdealCoprimeIdealExistsPred K M m J L) : IsIdealCoprimeIdealExistsPred K M m I L := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_61688, h_eq_hyp_5226, he⟩ := h₁
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_eq_zero_hyp_128, h_step_hyp_41072, matrix_linear_eq_zero_lem_1192⟩ := h₂
  refine ⟨a * c, b * d, A * C, B * D, ArtinGaloisNs2962.mul ha hc, ArtinGaloisNs2962.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_step_hyp_61688.mul_left h_eq_zero_hyp_128, h_eq_hyp_5226.mul_left h_step_hyp_41072, ?_⟩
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
        rw [matrix_linear_eq_zero_lem_1192]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * L := by
        ring

theorem artin_galois_prop_of_ideal_lem_2 {I J I' J' : Ideal (𝓞 K)} (h : IsIdealCoprimeIdealExistsPred K M m I J)
    (h' : IsIdealCoprimeIdealExistsPred K M m I' J') : IsIdealCoprimeIdealExistsPred K M m (I * I') (J * J') := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_61688, h_eq_hyp_5226, he⟩ := h
  obtain ⟨c, d, C, D, hc, hd, hC, hD, h_eq_zero_hyp_128, h_step_hyp_41072, matrix_linear_eq_zero_lem_1192⟩ := h'
  refine ⟨a * c, b * d, A * C, B * D, ArtinGaloisNs2962.mul ha hc, ArtinGaloisNs2962.mul hb hd, mul_ne_zero hA hC, mul_ne_zero hB hD,
    h_step_hyp_61688.mul_left h_eq_zero_hyp_128, h_eq_hyp_5226.mul_left h_step_hyp_41072, ?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    map_mul, map_mul]
  calc Ideal.span {a} * Ideal.span {c} * (Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) C) * (I * I')
      = (Ideal.span {a} * Ideal.relNorm (𝓞 K) A * I) * (Ideal.span {c} * Ideal.relNorm (𝓞 K) C * I') := by
        ring
    _ = (Ideal.span {b} * Ideal.relNorm (𝓞 K) B * J) * (Ideal.span {d} * Ideal.relNorm (𝓞 K) D * J') := by
        rw [he, matrix_linear_eq_zero_lem_1192]
    _ = Ideal.span {b} * Ideal.span {d} * (Ideal.relNorm (𝓞 K) B * Ideal.relNorm (𝓞 K) D) * (J * J') := by
        ring

theorem artin_galois_prop_of_ideal_lem_24 {I J L : Ideal (𝓞 K)} (hL : L ≠ ⊥)
    (h : IsIdealCoprimeIdealExistsPred K M m (I * L) (J * L)) : IsIdealCoprimeIdealExistsPred K M m I J := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_61688, h_eq_hyp_5226, he⟩ := h
  refine ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_61688, h_eq_hyp_5226, ?_⟩
  rw [← mul_assoc, ← mul_assoc] at he
  exact mul_right_cancel₀ hL he

theorem coprime_ne_of_ideal_lem {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (matrix_eq_zero_lem_168 : J ≠ ⊥ ∧ IsCoprime J m) :
    I * J ≠ ⊥ ∧ IsCoprime (I * J) m :=
  ⟨mul_ne_zero hI.1 matrix_eq_zero_lem_168.1, hI.2.mul_left matrix_eq_zero_lem_168.2⟩

theorem ideal_coprime_ne_zero_lem (m : Ideal (𝓞 K)) : (⊤ : Ideal (𝓞 K)) ≠ ⊥ ∧ IsCoprime (⊤ : Ideal (𝓞 K)) m := by
  refine ⟨top_ne_bot, ?_⟩
  rw [← Ideal.one_eq_top]
  exact isCoprime_one_left

theorem ideal_coprime_ne_lem_10 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
