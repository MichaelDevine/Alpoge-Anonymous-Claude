module

public import Proofs.ConvexMeasure.PlaneConvexMeasureLe

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.Plane

variable {P : Type} (G : ConvexMeasureNs1390 P)

def CoreArithmeticNs890 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.polynomial_rings_eq_lem_2166 a b r) →
    HasDerivAt (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem CoreArithmeticNs890.core_arithmetic_le_of_diff_lem (h : CoreArithmeticNs890 G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.polynomial_rings_eq_lem_2166 a b s)) r) :
    G.d q (G.polynomial_rings_eq_lem_2166 a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.tensor_liouville_eq_zero_lem_14 q (G.polynomial_rings_eq_lem_2166 a b r)).eq_or_lt with h0 | h0
  · have h1 := G.tensor_liouville_le_lem_212 a q (G.polynomial_rings_eq_lem_2166 a b r)
    rw [(G.prop_fld_1826 a b r (Set.Ioo_subset_Icc_self hr)).1, G.log_card_ne_zero_lem a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := integral_le_of_convex_lem G hab hd
  have ht := convex_measure_le_of_convex_has_deriv_lem (G.diff_convex_exists_lem a b q) hr hk
  simp only [convex_measure_eq_lem_1182, convex_measure_eq_lem_7322] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem CoreArithmeticNs890.card_eq_lem_318 (h : CoreArithmeticNs890 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.polynomial_rings_eq_lem_2166 a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.tensor_liouville_eq_zero_lem_14 a b).eq_or_lt with hab | hab
  · have h1 := G.tensor_liouville_le_lem_212 q a (G.polynomial_rings_eq_lem_2166 a b s)
    rw [(G.prop_fld_1826 a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, h_sum_le_hyp_80⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.diff_exists_lem_6 a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have h_mem_hyp_1344 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.tensor_liouville_le_lem_212 q (G.polynomial_rings_eq_lem_2166 a b r) (G.polynomial_rings_eq_lem_2166 a b s)
  rw [G.abs_eq_lem_808 a b (Set.Ioo_subset_Icc_self h_mem_hyp_1344) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.core_arithmetic_le_of_diff_lem a b q h_mem_hyp_1344 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem CoreArithmeticNs890.convex_measure_le_lem_1256 (h : CoreArithmeticNs890 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.tensor_liouville_le_lem_212 p a b
  have abelian_heights_eq_lem_1782 := G.tensor_liouville_le_lem_212 p b a
  rw [G.log_card_ne_zero_lem b a] at abelian_heights_eq_lem_1782
  obtain ⟨s, hs, h_eq_hyp_1210⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.tensor_liouville_eq_zero_lem_14 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.card_eq_lem_318 a b p hs
  rw [← h_eq_hyp_1210, max_self] at hp
  have hpq := G.tensor_liouville_le_lem_212 p (G.polynomial_rings_eq_lem_2166 a b s) q
  rw [G.log_card_ne_zero_lem (G.polynomial_rings_eq_lem_2166 a b s) q] at hpq
  rw [G.log_card_ne_zero_lem a p, G.log_card_ne_zero_lem b q, G.log_card_ne_zero_lem a q]
  rcases le_max_iff.1 (h.card_eq_lem_318 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem core_arithmetic_eq_lem_25714 (h : ¬CoreArithmeticNs890 G) {O : TensorLiouvilleNs156} (hG : G.TensorLiouvilleNs16 O) : AdmitsFlatTensorRealization O := by
  simp only [CoreArithmeticNs890, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := convex_measure_le_lem_1712 hk
  obtain ⟨F, -, hF, -⟩ := G.convex_measure_prop_of_has_deriv_lem a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end PlacedTensorLiouville.Plane
