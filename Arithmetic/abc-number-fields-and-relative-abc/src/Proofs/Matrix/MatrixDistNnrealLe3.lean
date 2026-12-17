import Proofs.General.AuxLemmas1378

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3206
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem aux_sym_3431 {L : Type} [aux_sym_7861 L] (v : aux_sym_9762 L) (x0 x1 z : aux_sym_6440 L) (m : ℝ≥0) (X c : ℝ)
    (h_step_54353 : aux_sym_2804 x0.aux_sym_2728 = X) (hX1 : aux_sym_2804 x1.aux_sym_2728 = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.aux_sym_344 (m • z))) :
    dist (v.aux_sym_344 (m • x0)) (v.aux_sym_344 (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have aux_sym_2679 : 0 ≤ X := h_step_54353 ▸ aux_sym_6881 _
  have m0 : (0 : ℝ) ≤ m := m.2
  have aux_sym_3679 : dist (v.aux_sym_344 (m • x0)) (v.aux_sym_344 (m • z)) ≤ 2 * m := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans ?_
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem]
    have h : dist x0.aux_sym_2728 z.aux_sym_2728 ≤ 2 := (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.aux_sym_344 (m • x0)) AuxNs423.o = m * X := by
    rw [v.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, h_step_54353]
  have ho : dist (v.aux_sym_344 (m • z)) AuxNs423.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x0)) AuxNs423.o,
        dist_comm (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x0))]
  have hvol := (v.dist_nnreal_eq_zero_lem (m • z) (m • z)).2.1
  have aux_sym_5047 := (v.dist_eq_zero_lem_4 (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.aux_sym_344 (m • z)) = m * v.b x1 (v.aux_sym_344 (m • z)) := by
    have h := v.aux_sym_1544 m 0 x1 (v.aux_sym_344 (m • z))
    rwa [aux_sym_6440.aux_eq_lem_6083] at h
  rw [bs, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, hX1] at aux_sym_5047
  have d0 := dist_nonneg (x := v.aux_sym_344 (m • z)) (y := AuxNs423.o)
  have sq : dist (v.aux_sym_344 (m • z)) AuxNs423.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.aux_sym_344 (m • x0)) (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x1))]

theorem aux_sym_10321 (aux_sym_5603 : auxDef_11220) (aux_sym_7634 : AuxNs1387) (h_step_2645 : auxDef_9424) : AuxNs3206 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have aux_sym_3139 : F.AuxNs149 (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_step_19014 := aux_sym_5603 F (0, 1) aux_sym_3139
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.aux_sym_2126 F.E (by simpa [aux_sym_154] using h_step_19014)
  have h_step_10213 : F.E.aux_sym_5734 = k * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.aux_sym_5829]; exact d.aux_eq_lem_5493 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_10213, F.aux_sym_7207,
        aux_sym_2482.aux_decl_350]
    push_cast
    ring
  dsimp only
  have h_step_18893 : F.AuxNs149 ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have h_step_9979 := aux_sym_5603 F ((u : ℤ), 1) h_step_18893
  obtain ⟨aux_sym_2477, aux_sym_3998, -, -⟩ := aux_sym_7634 F S (0, 1) hy aux_sym_3139
  obtain ⟨z, aux_sym_403, -, aux_sym_9322, aux_sym_7502⟩ := AuxNs2793.aux_lem_11091 d aux_sym_2477 ((k : ℝ≥0)⁻¹)
  have h_step_34924 : aux_sym_10033.AuxNs2652 z (ρ + 1) := by
    have h := aux_sym_7502 _ aux_sym_3998
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [aux_sym_154] using h_step_9979) aux_sym_403 h_step_34924
  have aux_sym_1771 := aux_sym_10033.aux_sym_1771 A.mass F.E.toAuxStruct29 hk 1 (by simp) (by simpa [aux_sym_154] using h_step_19014) k (by simp)
      (by positivity) z (ρ + 1) h_step_34924
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at aux_sym_1771
  have short := aux_sym_6440.dist_le_lem_184 (A.pl ℓ).aux_sym_1852 z ((k : ℝ≥0)⁻¹ • F.E.aux_sym_347 (0, 1))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at short
  have e0 : F.aux_sym_347 (0, 1) = F.E.aux_sym_347 (0, 1) := by
    simp only [aux_sym_2482.aux_sym_347, aux_sym_154, Int.cast_zero, Int.cast_one]
  have e1 : F.aux_sym_347 ((u : ℤ), 1) = F.E.aux_sym_347 (((u : ℤ) : ℚ), 1) := by
    simp only [aux_sym_2482.aux_sym_347, aux_sym_154, Int.cast_one]
  have h_step_27948 : dist z ((k : ℝ≥0)⁻¹ • F.E.aux_sym_347 (0, 1)) ≤ 2 := by rw [← e0]; exact aux_sym_9322
  have aux_sym_3415 : 0 ≤ aux_sym_2804 (F.E.aux_sym_347 (0, 1)).aux_sym_2728 := aux_sym_6881 _
  have hQ : aux_sym_2804 (F.E.aux_sym_347 (0, 1)).aux_sym_2728 ^ 2 / k - 2 * aux_sym_2804 (F.E.aux_sym_347 (0, 1)).aux_sym_2728 ≤
      (F.E.h A.mass).matrixDef_241 1 z (ρ + 1) - z.aux_sym_181 * ∑ v, (F.E.z v).aux_sym_181 := by
    nlinarith [aux_sym_1771, mul_le_mul_of_nonneg_right (short.trans h_step_27948) aux_sym_3415]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / k) ^ 2 - 2 * (aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.aux_sym_347 ((u : ℤ), 1))
          ((A.pl ℓ).aux_sym_344 (m • z)) := by
    have h := (A.pl ℓ).aux_sym_1544 (k : ℝ≥0)⁻¹ 0 (F.aux_sym_347 ((u : ℤ), 1)) ((A.pl ℓ).aux_sym_344 (m • z))
    rw [aux_sym_6440.aux_eq_lem_6083, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (aux_sym_2804 (F.E.aux_sym_347 (0, 1)).aux_sym_2728 ^ 2 / k - 2 * aux_sym_2804 (F.E.aux_sym_347 (0, 1)).aux_sym_2728) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.aux_sym_347 (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).aux_sym_344 (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have h_step_54353 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • F.aux_sym_347 (0, 1)).aux_sym_2728 = aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • F.aux_sym_347 ((u : ℤ), 1)).aux_sym_2728 = aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, h_step_2645 F _ _ h_step_18893 aux_sym_3139, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (aux_sym_3431 (A.pl ℓ) _ _ z m _ _ h_step_54353 hX1 aux_sym_9322 hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem aux_lem_32581 : auxDef_1476 := fun _ _ _ aux_sym_5603 aux_sym_7634 h_step_2645 => aux_sym_10321 aux_sym_5603 aux_sym_7634 h_step_2645

end aux_sym_5167.E.AuxNs430.aux_sym_8188.AuxNs3206
