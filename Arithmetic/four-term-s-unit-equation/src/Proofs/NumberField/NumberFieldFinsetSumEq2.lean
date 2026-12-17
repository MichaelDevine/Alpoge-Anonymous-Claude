import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs6417

theorem aux_eq_lem_4111 {R : Type} [CommRing R] (a b c d : R) :
    auxDef_523 ![a, b, c, d] = aux_sym_3862 ((a - b) ^ 2 - 4 * (c * d)) (a * b) (c * d) := rfl

theorem aux_eq_lem_9197 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    auxDef_523 (c • u) = c ^ 8 * auxDef_523 u := by
  simp only [auxDef_523, aux_sym_3862, Pi.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_lem_4414 {R : Type} [CommRing R] (x y : R) :
    aux_sym_187 (x, y) = ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4, -32] := rfl

theorem aux_eq_lem_7428 {R : Type} [CommRing R] (c a b d e : R) :
    c • ![a, b, d, e] = ![c * a, c * b, c * d, c * e] := by
  funext j
  fin_cases j <;> rfl

theorem aux_eq_lem_3278 {R : Type} {a b c d a' b' c' d' : R} (h0 : a = a') (h1 : b = b') (h2 : c = c')
    (h3 : d = d') : ![a, b, c, d] = ![a', b', c', d'] := by
  rw [h0, h1, h2, h3]

def auxDef_5116 {R : Type} [CommRing R] (X : R) : R :=
  2 * X ^ 8 - 224 * X ^ 6 + 2240 * X ^ 4 - 3584 * X ^ 2 + 512

theorem aux_sym_110 {R : Type} [CommRing R] (X p : R) :
    aux_sym_3862 (4 * ((X ^ 4 - 16) ^ 2 - p)) p (64 * X ^ 4) =
      256 * (p - (X - 2) ^ 8) * (p - (X + 2) ^ 8) * (p ^ 2 - p * auxDef_5116 X + (X ^ 2 + 4) ^ 8) := by
  unfold aux_sym_3862 auxDef_5116
  ring

theorem aux_eq_lem_8902 {R : Type} [CommRing R] (X p i : R) (hi : i ^ 2 = -1) :
    (p - (i * X - 2) ^ 8) * (p - (i * X + 2) ^ 8) = p ^ 2 - p * auxDef_5116 X + (X ^ 2 + 4) ^ 8 := by
  unfold auxDef_5116
  linear_combination (X ^ 16 * i ^ 14 - X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10
    + 2 * X ^ 8 * p - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6 + 2240 * X ^ 4 * p
    - 114688 * X ^ 4 - 3584 * X ^ 2 * p - 131072 * X ^ 2 + i ^ 12 * (-X ^ 16 - 32 * X ^ 14)
    + i ^ 10 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12)
    + i ^ 8 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10)
    + i ^ 6 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8)
    + i ^ 4 * (-X ^ 16 - 32 * X ^ 14 - 448 * X ^ 12 - 3584 * X ^ 10 + 2 * X ^ 8 * p
      - 17920 * X ^ 8 - 224 * X ^ 6 * p - 57344 * X ^ 6)
    + i ^ 2 * (X ^ 16 + 32 * X ^ 14 + 448 * X ^ 12 + 3584 * X ^ 10 - 2 * X ^ 8 * p
      + 17920 * X ^ 8 + 224 * X ^ 6 * p + 57344 * X ^ 6 - 2240 * X ^ 4 * p
      + 114688 * X ^ 4)) * hi

theorem aux_decl_388 {K : Type} [Field K] [CharZero K] (m p t X i : K) (h : aux_sym_3862 m p t = 0)
    (hm : m = 4 * ((X ^ 4 - 16) ^ 2 - p)) (ht : t = 64 * X ^ 4) (hi : i ^ 2 = -1) :
    ∃ W : K, W ^ 4 = X ^ 4 ∧ p = (W - 2) ^ 8 := by
  subst hm ht
  rw [aux_sym_110, ← aux_eq_lem_8902 X p i hi] at h
  have h_step_51120 : (256 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, sub_eq_zero, h_step_51120, false_or] at h
  rcases h with (h | h) | h | h
  · exact ⟨X, rfl, h⟩
  · exact ⟨-X, by ring, by rw [h]; ring⟩
  · exact ⟨i * X, by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, h⟩
  · exact ⟨-(i * X), by linear_combination X ^ 4 * (i ^ 2 - 1) * hi, by rw [h]; ring⟩

theorem aux_decl_354 {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 4 → K)
    (hs : ∑ i, v i = 0) (h3 : v 3 = -32) (ho : auxDef_523 v = 0) : ∃ P ∈ aux_sym_7777 K, v = aux_sym_187 P := by
  obtain ⟨X, hX⟩ := IsAlgClosed.exists_pow_nat_eq (-v 2 / 2) (by norm_num : 0 < 4)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  rw [Fin.sum_univ_four] at hs
  have h2 : v 2 = -2 * X ^ 4 := by rw [hX]; ring
  have h1 : v 1 = 32 + 2 * X ^ 4 - v 0 := by linear_combination hs - h2 - h3
  have aux_sym_6589 : v = ![v 0, 32 + 2 * X ^ 4 - v 0, -2 * X ^ 4, -32] := by
    rw [← h1, ← h2, ← h3]
    funext j
    fin_cases j <;> rfl
  rw [aux_sym_6589, aux_eq_lem_4111] at ho
  obtain ⟨W, hW, hp⟩ := aux_decl_388 _ _ _ X i ho (by ring) (by ring) hi
  obtain ⟨x, rfl⟩ : ∃ x, W = x + 1 := ⟨W - 1, by ring⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + x + 2) (by norm_num : 0 < 2)
  have hsum : (x ^ 2 + 3 - 2 * y) ^ 2 + (x ^ 2 + 3 + 2 * y) ^ 2 = 32 + 2 * X ^ 4 := by
    rw [← hW]
    linear_combination 8 * hy
  have aux_sym_8200 : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
    linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
  have hq : (v 0 - (x ^ 2 + 3 - 2 * y) ^ 2) * (v 0 - (x ^ 2 + 3 + 2 * y) ^ 2) = 0 := by
    linear_combination (-v 0) * hsum + aux_sym_8200 - hp
  rw [aux_sym_6589]
  rcases mul_eq_zero.1 hq with h | h
  · refine ⟨(x, y), hy, ?_⟩
    rw [aux_eq_lem_4414]
    exact aux_eq_lem_3278 (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl
  · refine ⟨(x, -y), by show (-y) ^ 2 = x ^ 3 + x + 2; rw [neg_sq]; exact hy, ?_⟩
    rw [aux_eq_lem_4414]
    exact aux_eq_lem_3278 (by linear_combination h) (by linear_combination -hsum - h) (by rw [← hW]) rfl

end AuxNs6417

theorem AuxNs6417 : AuxNs3403 := by
  intro K _ _ _ u
  constructor
  · rintro ⟨hs, ho⟩
    by_cases h3 : u 3 = 0
    · have aux_sym_6589 : u = ![u 0, u 1, u 2, 0] := by
        rw [← h3]
        funext j
        fin_cases j <;> rfl
      rw [Fin.sum_univ_four, h3] at hs
      rw [aux_sym_6589, AuxNs6417.aux_eq_lem_4111] at ho
      have h_step_21241 : (u 0 - u 1) ^ 8 = 0 := by rw [← ho]; unfold aux_sym_3862; ring
      have aux_sym_3145 : u 0 - u 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h_step_21241
      refine ⟨u 0, Or.inl ?_⟩
      conv_lhs => rw [aux_sym_6589]
      rw [AuxNs6417.aux_eq_lem_7428]
      exact AuxNs6417.aux_eq_lem_3278 (by ring) (by linear_combination -aux_sym_3145)
        (by linear_combination hs + aux_sym_3145) (by ring)
    · obtain ⟨c, h_step_12036⟩ : ∃ c : K, c = -u 3 / 32 := ⟨_, rfl⟩
      have hc : c ≠ 0 := by
        intro h
        rw [h_step_12036] at h
        apply h3
        linear_combination -32 * h
      have h_step_38136 : (c⁻¹ • u) 3 = -32 := by
        show c⁻¹ * u 3 = -32
        rw [inv_mul_eq_iff_eq_mul₀ hc, h_step_12036]
        ring
      have hvs : ∑ i, (c⁻¹ • u) i = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
      have hvo : auxDef_523 (c⁻¹ • u) = 0 := by rw [AuxNs6417.aux_eq_lem_9197, ho, mul_zero]
      obtain ⟨P, hP, aux_sym_10432⟩ := AuxNs6417.aux_decl_354 _ hvs h_step_38136 hvo
      refine ⟨c, Or.inr ⟨P, hP, ?_⟩⟩
      rw [← aux_sym_10432, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨c, h | ⟨⟨x, y⟩, hP, h⟩⟩ <;> subst h
    · constructor
      · rw [Fin.sum_univ_four]
        show c * 1 + c * 1 + c * (-2) + c * 0 = 0
        ring
      · rw [AuxNs6417.aux_eq_lem_9197, AuxNs6417.aux_eq_lem_4111]
        unfold aux_sym_3862
        ring
    · have hy : y ^ 2 = x ^ 3 + x + 2 := hP
      constructor
      · rw [Fin.sum_univ_four, AuxNs6417.aux_eq_lem_4414]
        show c * (x ^ 2 + 3 - 2 * y) ^ 2 + c * (x ^ 2 + 3 + 2 * y) ^ 2 + c * (-2 * (x + 1) ^ 4)
          + c * (-32) = 0
        linear_combination (8 * c) * hy
      · rw [AuxNs6417.aux_eq_lem_9197, AuxNs6417.aux_eq_lem_4414, AuxNs6417.aux_eq_lem_4111]
        have hz : aux_sym_3862 (4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8)) ((x + 1 - 2) ^ 8)
            (64 * (x + 1) ^ 4) = 0 := by
          rw [AuxNs6417.aux_sym_110]
          simp only [sub_self, mul_zero, zero_mul]
        have hm : ((x ^ 2 + 3 - 2 * y) ^ 2 - (x ^ 2 + 3 + 2 * y) ^ 2) ^ 2 -
            4 * (-2 * (x + 1) ^ 4 * -32) = 4 * (((x + 1) ^ 4 - 16) ^ 2 - (x + 1 - 2) ^ 8) := by
          linear_combination 64 * (x ^ 2 + 3) ^ 2 * hy
        have hp : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x + 1 - 2) ^ 8 := by
          linear_combination (-4 * ((x ^ 2 + 3) ^ 2 - 4 * y ^ 2 + (x - 1) ^ 4)) * hy
        have ht : -2 * (x + 1) ^ 4 * -32 = 64 * (x + 1) ^ 4 := by ring
        rw [hm, hp, ht, hz, mul_zero]

end aux_sym_5167.AuxNs2095
