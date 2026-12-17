import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Matrix.MatrixComplex8

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace IntermediateFieldNumberFieldNs19

theorem aux_lem_29734 {c : aux_sym_4014} {n : ℕ} (h : auxDef_3593 c n) (a : ℕ) : auxDef_3593 c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem of_complex_lem_292 [Algebra aux_sym_4014 ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : complexSumDef_61 p n) (k : ℕ) : complexSumDef_61 p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem of_mvpoly_complex_lem_37 [Algebra aux_sym_4014 ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : AuxStruct297} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) aux_sym_4014}
    {Φ : ι → (MvPolynomial (Fin G) aux_sym_4014)[X]}
    (h : aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 p f L δ n u₀ l Φ) (a : ℕ) :
    aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨aux_sym_1403, de, aux_sym_1808, le, r, s, q, hrs, e, aux_sym_3308⟩, ev⟩ := h i
  exact ⟨⟨aux_sym_1403, de, aux_sym_1808, aux_lem_29734 le a, r, s, q, hrs, e, aux_lem_29734 aux_sym_3308 a⟩, ev⟩

theorem eq_of_matrix_complex_lem_13 {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (h_step_54887 : Ω.IsSymm)
    (b : aux_sym_6119 (Fin G) 4) : aux_sym_296 4 Ω 0 b = aux_sym_1156 M Ω (AuxNs962.auxDef_10543 c₀ h b) := by
  simp [aux_sym_1156, aux_sym_296, aux_sym_288, AuxNs962.aux_eq_lem_3121, sym, aux_eq_lem_12187 h_step_54887, aux_sym_6445.aux_eq_lem_5043]

theorem card_lem_4 (G : ℕ) : Fintype.card (aux_sym_6119 (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem aux_lem_12963 (hC : auxDef_132) {L : AuxStruct297} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem finrank_log_ne_zero_of_number_field_lem_4 [Algebra aux_sym_4014 ℂ] (hA : matrixAlgHomComplexDef) (hC : auxDef_132) {G M : ℕ} {L : AuxStruct297} [NumberField L]
    (z : AuxNs4635 G M L) (hz : z.i = aux_sym_363 L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      complexSumDef_61 (matrixComplexDef_130 z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := aux_lem_12963 hC z.y
  let y : aux_sym_6119 (Fin G) 4 → L := fun b => d * z.y (AuxNs962.auxDef_10543 c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, aux_sym_2075⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [card_lem_4] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : aux_sym_4014)) m z.aux_sym_5808 ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := aux_sym_4014), fun h => aux_sym_2075 b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  refine ⟨κ / z.i d, div_ne_zero aux_sym_6518 ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [eq_of_matrix_complex_lem_13 c₀ e z.aux_sym_5808.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [aux_sym_363, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem eq_of_option_lem_15 {L : AuxStruct297} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    aux_sym_282 (fun m => d * v m) = .C (.C (d : aux_sym_4014)) * aux_sym_282 v := by
  simp only [aux_sym_282, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem of_option_lem_26 {L : AuxStruct297} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : mvpolyPolyLocalizationDef (aux_sym_282 v)) : mvpolyPolyLocalizationDef (aux_sym_282 fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : aux_sym_4014) : MvPolynomial (Fin G) aux_sym_4014) ≠ 0 := by simpa using d₀
  rw [eq_of_option_lem_15]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem log_ne_zero_of_number_field_finrank_lem [Algebra aux_sym_4014 ℂ] (hC : auxDef_132) (hR : mvpolyFinrankOptionDef) (hM : numberFieldFinrankExpDef_8) {G M : ℕ}
    {L : AuxStruct297} [NumberField L] (z : AuxNs4635 G M L) (hz : z.i = aux_sym_363 L) (M₀ : M ≠ 0)
    (hdvd : 4 * (auxDef_1742 G 4).factorial ∣ M) {f : Option (Fin G) → aux_sym_6119 (Fin G) 4} (hf : AuxNs670 z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + auxDef_1742 G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ auxDef_1742 G 4 *
          ((G + 2 : ℝ) ^ auxDef_1742 G 4 * D + auxDef_1742 G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, aux_sym_5167.aux_sym_6953.AuxNs108.AuxNs1574 (matrixComplexDef_130 z.Ω) f L (auxDef_1742 G 4) k u₀ l Φ := by
  set δ := auxDef_1742 G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have aux_sym_6589 : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, mvpolyPolyLocalizationDef (aux_sym_282 v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, matrixComplexDef_130 z.Ω b (f none) ≠ 0 →
        (aux_sym_282 v).eval₂ (MvPolynomial.aeval (aux_decl_202 (matrixComplexDef_130 z.Ω) f b)).toRingHom
          (aux_sym_177 (matrixComplexDef_130 z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [aux_sym_282, mvpolyPolyLocalizationDef] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, of_option_lem_26 d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [eq_of_option_lem_15, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v aux_sym_6589 using aux_sym_6589
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (aux_sym_6119 (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [card_lem_4]; linarith) (by positivity) fun i => ⟨(aux_sym_6589 i).1, (aux_sym_6589 i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (aux_sym_282 (v i)).leadingCoeff,
    fun i => (aux_sym_282 (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (aux_decl_202 (matrixComplexDef_130 z.Ω) f b) (aux_sym_282 (v i)).leadingCoeff =
      (MvPolynomial.aeval (aux_decl_202 (matrixComplexDef_130 z.Ω) f b)).toRingHom (aux_sym_282 (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (aux_sym_6589 i).1.1, (aux_sym_6589 i).2.2 b hb, mul_zero]

theorem log_le_lem_291 {G D δ : ℕ} {F h lm aux_sym_3262 : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : aux_sym_3262 ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + aux_sym_3262 ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have aux_sym_6521 : (t : ℝ) ≤ T := by linarith
  have aux_sym_1183 : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have aux_sym_8380 : 0 ≤ T := by linarith
  have h_step_6257 : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := h_step_6257.trans aux_sym_6521
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) aux_sym_6521
  have h_step_52920 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast h_step_52920) aux_sym_6521
  have h_step_17156 : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) aux_sym_6521
  have aux_sym_3388 : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) aux_sym_1183 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have aux_sym_8729 : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have aux_sym_918 : 1 ≤ P := one_le_pow₀ (by linarith)
  have aux_sym_3199 : 1 ≤ P ^ 2 := one_le_pow₀ aux_sym_918
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) h_step_52920)
  have h_step_37854 : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have aux_sym_1531 : (0 : ℝ) ≤ D := D.cast_nonneg
  have aux_sym_7472 : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD aux_sym_1531 (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left aux_sym_8380 aux_sym_918)
      exact mul_le_mul_of_nonneg_right this h₀
    have aux_sym_7858 : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA aux_sym_7472 (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul aux_sym_1183 aux_sym_8729 zero_le_one aux_sym_8380
        linarith
      have := mul_le_mul aux_sym_3199 this zero_le_one (by positivity)
      linarith
    have aux_sym_7858 : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left aux_sym_3388 aux_sym_8380
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have aux_sym_755 := mul_le_mul_of_nonneg_right aux_sym_7858 (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have aux_sym_6595 : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have aux_sym_8197 : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have h_step_33036 : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : aux_sym_3262 ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_7858 : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have h_step_2231 : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) aux_sym_8380
    have aux_sym_7858 : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) aux_sym_8380
      have e : T ^ 2 = T * T := by ring
      linarith
    have aux_sym_755 : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) aux_sym_8729
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) aux_sym_1183 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) aux_sym_3199
      _ = T ^ 12 * P ^ 2 := by ring
  have aux_sym_8407 : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have aux_sym_5336 := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have aux_sym_5555 := mul_le_mul_of_nonneg_right aux_sym_8407 (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end IntermediateFieldNumberFieldNs19

open IntermediateFieldNumberFieldNs19 in
theorem aux_decl_360 : matrixAlgHomComplexDef → auxDef_132 → mvpolyFinrankOptionDef → numberFieldFinrankExpDef_8 → auxDef_85 := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, aux_sym_1264⟩ := finrank_log_ne_zero_of_number_field_lem_4 hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := log_ne_zero_of_number_field_finrank_lem hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    of_complex_lem_292 aux_sym_1264 k, u₀, l, Φ, of_mvpoly_complex_lem_37 heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := log_le_lem_291 (δ := auxDef_1742 G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, auxDef_6927]
  push_cast at key ⊢
  exact key

end AuxNs4304.AuxNs108
