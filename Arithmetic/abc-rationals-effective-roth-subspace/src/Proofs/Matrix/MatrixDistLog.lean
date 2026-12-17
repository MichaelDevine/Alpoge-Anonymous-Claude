import Proofs.Finset.NnrealFinsetSumEq12
import Proofs.Measure.MeasureMatrixTendstoDefs2

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

def distLogNnrealDef_4 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_3536} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : AuxNs6612 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ}
        (S : AuxNs2854 d n),
    A.AuxNs1526 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.logDef_41 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).aux_sym_344 (m • (k : ℝ≥0)⁻¹ • F.aux_decl_154 (0, 1)))
            ((A.pl ℓ).aux_sym_344 (m • (k : ℝ≥0)⁻¹ • F.aux_decl_154 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (aux_sym_2804 (F.aux_decl_154 (0, 1)).aux_sym_2728 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

private theorem dist_le_of_nnreal_lem_26 {L : Type} [aux_sym_7861 L] (v : aux_sym_9762 L) (x₀ x₁ z : aux_sym_6440 L)
    (m : ℝ≥0) (X c : ℝ) (h_step_36059 : aux_sym_2804 x₀.aux_sym_2728 = X) (hX₁ : aux_sym_2804 x₁.aux_sym_2728 = X) (hz : dist z x₀ ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x₁ (v.aux_sym_344 (m • z))) :
    dist (v.aux_sym_344 (m • x₀)) (v.aux_sym_344 (m • x₁)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have hX : 0 ≤ X := h_step_36059 ▸ aux_sym_6881 _
  have hm : (0 : ℝ) ≤ m := m.2
  have aux_sym_3679 : dist (v.aux_sym_344 (m • x₀)) (v.aux_sym_344 (m • z)) ≤ 2 * m := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans ?_
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem]
    have h : dist x₀.aux_sym_2728 z.aux_sym_2728 ≤ 2 :=
      (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 x₀ z).trans ((dist_comm x₀ z).le.trans hz)
    nlinarith
  have e₀ : dist (v.aux_sym_344 (m • x₀)) AuxNs423.o = m * X := by
    rw [v.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, h_step_36059]
  have ho : dist (v.aux_sym_344 (m • z)) AuxNs423.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x₀)) AuxNs423.o,
      dist_comm (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x₀))]
  have aux_sym_5047 := (v.dist_eq_zero_lem_4 (m • x₁) (m • z)).2 _ (v.dist_nnreal_eq_zero_lem (m • z) (m • z)).2.1
  have bs : v.b (m • x₁) (v.aux_sym_344 (m • z)) = m * v.b x₁ (v.aux_sym_344 (m • z)) := by
    simpa [aux_sym_6440.aux_eq_lem_6083] using v.aux_sym_1544 m 0 x₁ (v.aux_sym_344 (m • z))
  rw [bs, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, hX₁] at aux_sym_5047
  have sq : dist (v.aux_sym_344 (m • z)) AuxNs423.o ^ 2 ≤ (m * (X + 2)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg ho 2
  have key : dist (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x₁)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb hm]
  linarith [dist_triangle (v.aux_sym_344 (m • x₀)) (v.aux_sym_344 (m • z)) (v.aux_sym_344 (m • x₁))]

theorem aux_lem_23296 : distLogNnrealDef_4 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have adm : ∀ u : ℤ, 0 ≤ u → F.AuxNs331 (u, 1) := fun u hu =>
    ⟨isCoprime_one_right, one_ne_zero, fun v h => by have := hN v; rw [mul_one] at h; omega⟩
  have h_step_51587 := aux_lem_2138 F (0, 1) (adm 0 le_rfl)
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.aux_sym_9712.aux_sym_2126 F.aux_sym_2742 (by simpa [aux_sym_154] using h_step_51587)
  have h_step_10213 : F.aux_sym_2742.aux_sym_5734 = k * ρ := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, F.aux_sym_3438]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.aux_sym_2742.z v) = d.D y := fun v => by
      rw [F.fld_1619]; exact d.aux_eq_lem_5493 _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_step_10213,
      F.aux_sym_7207, AuxNs6612.logDef_41]
    push_cast
    ring
  dsimp only
  obtain ⟨h_step_6170, aux_sym_5521, -, -⟩ := aux_lem_3292 F S (0, 1) hy (adm 0 le_rfl)
  obtain ⟨z, aux_sym_403, -, aux_sym_9322, aux_sym_7502⟩ := AuxNs2793.aux_lem_11091 d h_step_6170 ((k : ℝ≥0)⁻¹)
  have h_step_34924 : aux_sym_10033.AuxNs2652 z (ρ + 1) := by
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    have h := aux_sym_7502 _ aux_sym_5521
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne')
    (by simpa [aux_sym_154] using aux_lem_2138 F _ (adm u u.cast_nonneg)) aux_sym_403 h_step_34924
  have aux_sym_1771 := aux_sym_10033.aux_sym_1771 A.mass F.aux_sym_2742.toAuxStruct29 hk 1 (by simp) (by simpa [aux_sym_154] using h_step_51587) k (by simp)
    (by positivity) z (ρ + 1) h_step_34924
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero, NNReal.coe_natCast] at aux_sym_1771
  have short := aux_sym_6440.dist_le_lem_184 (A.pl ℓ).aux_sym_1852 z ((k : ℝ≥0)⁻¹ • F.aux_decl_154 (0, 1))
  rw [aux_sym_6440.eq_of_nnreal_lem_268] at short
  have e₀ : F.aux_decl_154 (0, 1) = F.aux_sym_2742.aux_sym_347 (0, 1) := by
    simp only [AuxNs6612.aux_decl_154, aux_sym_154, Int.cast_zero, Int.cast_one]
  have e₁ : F.aux_decl_154 ((u : ℤ), 1) = F.aux_sym_2742.aux_sym_347 (((u : ℤ) : ℚ), 1) := by
    simp only [AuxNs6612.aux_decl_154, aux_sym_154, Int.cast_one]
  rw [← e₀] at aux_sym_1771
  set X := aux_sym_2804 (F.aux_decl_154 (0, 1)).aux_sym_2728 with hX
  have h_step_36059 : 0 ≤ X := aux_sym_6881 _
  clear_value X
  have hQ : X ^ 2 / k - 2 * X ≤
      (F.aux_sym_2742.h A.mass).matrixDef_241 1 z (ρ + 1) - z.aux_sym_181 * ∑ v, (F.aux_sym_2742.z v).aux_sym_181 := by
    nlinarith [aux_sym_1771, mul_le_mul_of_nonneg_right (short.trans aux_sym_9322) h_step_36059]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((X / k) ^ 2 - 2 * (X / k)) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤
      (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.aux_decl_154 ((u : ℤ), 1)) ((A.pl ℓ).aux_sym_344 (m • z)) := by
    have h := (A.pl ℓ).aux_sym_1544 (k : ℝ≥0)⁻¹ 0 (F.aux_decl_154 ((u : ℤ), 1)) ((A.pl ℓ).aux_sym_344 (m • z))
    rw [aux_sym_6440.aux_eq_lem_6083, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e₁]
    rw [← mm] at G
    have hG := (sub_le_sub_right (mul_le_mul_of_nonneg_left hQ m.coe_nonneg)
      (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le))
    field_simp
  have h_step_24569 : aux_sym_2804 ((k : ℝ≥0)⁻¹ • F.aux_decl_154 (0, 1)).aux_sym_2728 = X / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, ← hX, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX₁ : aux_sym_2804 ((k : ℝ≥0)⁻¹ • F.aux_decl_154 ((u : ℤ), 1)).aux_sym_2728 = X / k := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871,
      aux_lem_32412 F _ _ (adm u u.cast_nonneg) (adm 0 le_rfl), ← hX,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (dist_le_of_nnreal_lem_26 (A.pl ℓ) _ _ z m _ _ h_step_24569 hX₁ aux_sym_9322 hb).trans (le_of_eq ?_)
  congr 2
  ring

end aux_sym_4781.AuxNs3552
