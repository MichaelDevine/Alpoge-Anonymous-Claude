import Proofs.NumberField.NumberFieldMvpolyPolyNeZero7
import Proofs.NumberField.NumberFieldMvpolyMatrixEq34
import Proofs.NumberField.NumberFieldMvpolyFinrank128

noncomputable section

namespace aux_sym_4781.AuxNs6255

open _root_.NumberField Polynomial Module aux_sym_5167 aux_sym_5167.D

private theorem le_of_number_field_ring_hom_lem_2 {F : Type} [Field F] [NumberField F] (x : F) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

section

private theorem card_le_lem_406 {K : Type} [Field K]
    {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) : c.support.card ≤ n + 1 := by
  have hsum : ∀ m ∈ c.support, m 0 + m 1 = n := fun m hm => by
    have h := hc (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at h
  simpa using Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 0)
    (t := Finset.range (n + 1)) (fun m hm => by grind)
    fun m₁ h₁ m₂ h₂ he => by
      ext i
      fin_cases i
      · exact he
      · have := hsum m₁ h₁
        have := hsum m₂ h₂
        simp only at he
        simp only [Fin.mk_one, Fin.isValue]
        omega

private theorem mvpoly_norm_le_of_number_field_lem_2 {K : Type} [Field K] [NumberField K]
    {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) {B M : ℝ} (hB : 0 ≤ B)
    (hM : 1 ≤ M) (h_step_36023 : ∀ m, house (c.coeff m) ≤ B) (v : Fin 2 → K) (φ : K →+* ℂ)
    (aux_sym_6589 : ∀ i, ‖φ (v i)‖ ≤ M) :
    ‖φ (MvPolynomial.eval v c)‖ ≤ (n + 1) * B * M ^ n := by
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h_step_12338 : ∀ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ B * M ^ n := by
    intro m hm
    have aux_sym_8921 : ∑ i ∈ m.support, m i = n := by
      have h := hc (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      simpa only [Finsupp.sum] using h
    rw [map_mul, norm_mul, map_prod, norm_prod, ← aux_sym_8921, ← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    · exact (norm_embedding_le_house _ φ).trans (h_step_36023 m)
    · rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_6589 i) _
  calc ∑ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖
      ≤ c.support.card * (B * M ^ n) := by
        simpa using Finset.sum_le_sum h_step_12338
    _ ≤ (n + 1) * B * M ^ n := by
        rw [mul_assoc]
        gcongr
        exact_mod_cast card_le_lem_406 hc

private theorem mvpoly_coeff_le_of_number_field_lem {F : Type} [Field F] [NumberField F]
    {P : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ m, house ((P.coeff m : 𝓞 F) : F) ≤ B) (i : ℕ) (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.rename ![(0 : Fin 5), 2] P * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F)
      ≤ B := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs
  · rw [mul_one]
    have hinj : Function.Injective ![(0 : Fin 5), 2] := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
    by_cases hex : ∃ u : Fin 2 →₀ ℕ, u.mapDomain ![(0 : Fin 5), 2] = μ - Finsupp.single 1 i
    · obtain ⟨u, hu⟩ := hex
      rw [← hu, MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hP u
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd ⟨u, hu⟩ hex]
      simp [house, hB]
  · simp [house, hB]

theorem coeff_le_of_number_field_mvpoly_lem {F : Type} [Field F] [NumberField F] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2 a N G) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ B) (μ : Fin 5 →₀ ℕ) :
    house (((mvpolyEvalDef_16 G).coeff μ : 𝓞 F) : F) ≤ (N + 1) * B := by
  have hsum : mvpolyEvalDef_16 G = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) * MvPolynomial.X 1 ^ i := by
    rw [mvpolyEvalDef_16, eval₂_eq_sum_range, hG.natDegree_eq]
    rfl
  rw [hsum, MvPolynomial.coeff_sum]
  have h_step_12338 : ∀ i ∈ Finset.range (N + 1), house (((MvPolynomial.rename ![(0 : Fin 5), 2]
      (G.coeff i) * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F) ≤ B :=
    fun i _ => mvpoly_coeff_le_of_number_field_lem hB (hc i) i μ
  have := card_sum_le_of_number_field_lem _ _ h_step_12338
  rw [Finset.card_range] at this
  exact_mod_cast this

end

section
variable {F : Type} [Field F] [NumberField F]

theorem exp_le_lem_274 (v : 𝓞 F) : house (v : F) ≤ Real.exp (aux_sym_349.aux_sym_2211 v) := by
  rw [aux_sym_349.aux_sym_2211, Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem aux_le_lem_2355 (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) :
    aux_sym_349.aux_sym_2211 v ≤ b := by
  rw [aux_sym_349.aux_sym_2211, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hb) h

private theorem exp_sqrt_le_of_log_lem_2 {d : ℕ} {D Y : ℝ} (hD : 1 ≤ |D|) (hY : 1 + Real.log |D| ≤ Y) :
    (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
  have hl : 0 ≤ Real.log |D| := Real.log_nonneg hD
  have hs : Real.sqrt |D| ≤ |D| := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hD), Real.sqrt_nonneg |D|]
  have h_step_38452 : (2 : ℝ) ^ d ≤ Real.exp d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) d
  have hM : Real.sqrt |D| * 2 ^ d + 2 ≤ Real.exp (d + 2 + Real.log |D|) := by
    have h1 : Real.sqrt |D| * 2 ^ d ≤ Real.exp (Real.log |D| + d) := by
      rw [Real.exp_add, Real.exp_log (by linarith)]
      gcongr
    have h2 : (1 : ℝ) ≤ Real.exp (Real.log |D| + d) := Real.one_le_exp (by positivity)
    calc Real.sqrt |D| * 2 ^ d + 2 ≤ 3 * Real.exp (Real.log |D| + d) := by linarith
      _ ≤ Real.exp 2 * Real.exp (Real.log |D| + d) := by
          gcongr
          linarith [Real.add_one_le_exp (2 : ℝ)]
      _ = Real.exp (d + 2 + Real.log |D|) := by rw [← Real.exp_add]; ring_nf
  calc (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d
      ≤ Real.exp d * Real.exp (d + 2 + Real.log |D|) ^ d := by
        gcongr
        linarith [Real.add_one_le_exp (d : ℝ)]
    _ = Real.exp (d + d * (d + 2 + Real.log |D|)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
        gcongr
        have aux_sym_6653 : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hY (sq_nonneg ((d : ℝ) + 2)),
          mul_nonneg hl (add_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) (by positivity : (0 : ℝ) ≤ 3 * d + 4))]

theorem finrank_exp_le_of_ideal_lem (x z m : 𝓞 F) (hx : x ≠ 0) {h Y : ℝ} (hh : 0 ≤ h)
    (hY : 1 + Real.log |(discr F : ℝ)| ≤ Y) (hxh : house (x : F) ≤ Real.exp (h + Y))
    (h_step_20032 : house (z : F) ≤ Real.exp (h + 2 * Y)) (h_step_20972 : house (m : F) ≤ Real.exp (finrank ℚ F * Y))
    (hN : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)|)
    (hm : m ∈ Ideal.span {z, x}) :
    ∃ u₁ aux_sym_2424 : 𝓞 F, u₁ * x + aux_sym_2424 * z = m ∧
      house (aux_sym_2424 : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * Y) ∧
      house (u₁ : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * Y) := by
  set d := finrank ℚ F
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_step_40752 : 1 ≤ Y := by linarith
  obtain ⟨v₂, v₁, aux_sym_6589⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨q, hq⟩ := finrank_sqrt_le_of_number_field_lem x v₂ hx
  set aux_sym_2424 := v₂ - q * x
  have hu₂ : house (aux_sym_2424 : F) ≤ Real.exp (h + ((d + 2) ^ 2 + 1) * Y) := by
    calc house (aux_sym_2424 : F) ≤ house (x : F) * (d * (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d) := hq
      _ ≤ Real.exp (h + Y) * Real.exp ((d + 2) ^ 2 * Y) := by
          gcongr
          exact exp_sqrt_le_of_log_lem_2 hD hY
      _ = Real.exp (h + ((d + 2) ^ 2 + 1) * Y) := by rw [← Real.exp_add]; ring_nf
  refine ⟨v₁ + q * z, aux_sym_2424, by rw [← aux_sym_6589]; ring, hu₂, ?_⟩
  set u₁ := v₁ + q * z
  have hrel : (u₁ : F) * x = m - aux_sym_2424 * z := by
    rw [← aux_sym_6589]
    push_cast [u₁, aux_sym_2424]
    ring
  set A : ℝ := 2 * h + ((d + 2) ^ 2 + 3) * Y
  have aux_sym_8200 : house ((u₁ : F) * x) ≤ 2 * Real.exp A := by
    have h2 : house (m : F) ≤ Real.exp A :=
      h_step_20972.trans (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (d : ℝ)]))
    have h3 : house (aux_sym_2424 : F) * house (z : F) ≤ Real.exp A := by
      calc house (aux_sym_2424 : F) * house (z : F)
          ≤ Real.exp (h + ((d + 2) ^ 2 + 1) * Y) * Real.exp (h + 2 * Y) :=
            mul_le_mul hu₂ h_step_20032 (house_nonneg _) (Real.exp_pos _).le
        _ = Real.exp A := by rw [← Real.exp_add]; congr 1; simp only [A]; ring
    rw [hrel]
    linarith [aux_le_lem_9123 (m : F) (aux_sym_2424 * z), house_mul_le (aux_sym_2424 : F) z]
  have h_step_54988 : max 1 (house (x : F)) ^ (finrank ℚ F - 1) ≤ Real.exp ((d - 1) * (h + Y)) := by
    calc max 1 (house (x : F)) ^ (finrank ℚ F - 1) ≤ Real.exp (h + Y) ^ (finrank ℚ F - 1) := by
          gcongr
          exact max_le (Real.one_le_exp (by linarith)) hxh
      _ = Real.exp ((d - 1) * (h + Y)) := by
          rw [← Real.exp_nat_mul, Nat.cast_sub Module.finrank_pos, Nat.cast_one]
  refine le_of_number_field_ring_hom_lem_2 _ (Real.exp_pos _).le fun φ => ?_
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (d * h - d))
  calc ‖φ (u₁ : F)‖ * Real.exp (d * h - d) ≤ ‖φ (u₁ : F)‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
        gcongr
    _ ≤ house ((u₁ : F) * x) * max 1 (house (x : F)) ^ (finrank ℚ F - 1) :=
        finrank_norm_le_of_number_field_lem_3 (u₁ : F) x φ
    _ ≤ Real.exp 1 * Real.exp A * Real.exp ((d - 1) * (h + Y)) := by
        refine mul_le_mul (aux_sym_8200.trans ?_) h_step_54988 (pow_nonneg (le_max_of_le_left zero_le_one) _)
          (by positivity)
        gcongr
        linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp (1 + A + (d - 1) * (h + Y)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (h + ((d + 2) ^ 2 + 2 * d + 4) * Y + (d * h - d)) := by
        rw [Real.exp_le_exp]
        simp only [A]
        nlinarith [mul_le_mul_of_nonneg_left h_step_40752 (by linarith : (0 : ℝ) ≤ d + 2)]
    _ = _ := by rw [Real.exp_add]

end

section

private theorem mvpoly_alg_hom_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (x z : 𝓞 F) :
    (algebraMap (𝓞 F) F).comp (MvPolynomial.eval ![x, z]) =
      (MvPolynomial.eval ![(x : F), (z : F)]).comp (MvPolynomial.map (algebraMap (𝓞 F) F)) :=
  MvPolynomial.ringHom_ext (fun r => by simp) fun i => by fin_cases i <;> simp

theorem mvpoly_exp_eq_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] {a N : ℕ}
    {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2 a N aux_sym_5294) (hN : 1 ≤ N) {Λ : ℝ}
    (hc : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) {s t : F}
    (aux_sym_2202 : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t]) s = 0) (x z : 𝓞 F)
    (hzx : (z : F) = t * x) {M : ℝ} (hM : 1 ≤ M) (h_step_42628 : house (x : F) ≤ M)
    (h_step_52167 : house (z : F) ≤ M) :
    ∃ y : 𝓞 F, (y : F) = s * (x : F) ^ a ∧ aux_sym_5294.eval₂ (MvPolynomial.eval ![x, z]) y = 0 ∧
      house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * M ^ a) := by
  have hF := of_mvpoly_lem_80 hG
  have h_step_41509 := mvpoly_eval_eq_zero_lem_2 hF (x : F) aux_sym_2202
  rw [show (![(x : F), (x : F) * t] : Fin 2 → F) = ![(x : F), (z : F)] by rw [hzx, mul_comm]]
    at h_step_41509
  have hcomm := mvpoly_alg_hom_of_number_field_lem_2 x z
  have hint : IsIntegral (𝓞 F) (s * (x : F) ^ a) := by
    refine ⟨aux_sym_5294.map (MvPolynomial.eval ![x, z]), hG.monic.map _, ?_⟩
    rwa [eval₂_map, hcomm, ← eval₂_map]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, hy, IsFractionRing.injective (𝓞 F) F ?_, ?_⟩
  · rwa [map_zero, Polynomial.hom_eval₂, hcomm, ← eval₂_map, hy]
  have hΛ : ∀ i m, house (((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).coeff i).coeff m) ≤ Real.exp Λ := fun i m => by
    rw [numberFieldMvpolyAlgHomDef_10, coeff_map, MvPolynomial.coeff_map]
    exact aux_sym_3276 (hc i m)
  have h_step_12914 : ∀ φ : F →+* ℂ, ∀ j, ‖φ ((![(x : F), (z : F)] : Fin 2 → F) j)‖ ≤ M := fun φ j => by
    fin_cases j
    · exact (norm_embedding_le_house _ φ).trans h_step_42628
    · exact (norm_embedding_le_house _ φ).trans h_step_52167
  have he : 1 ≤ (a * N + 1) * Real.exp Λ := by
    have := Real.one_le_exp ((Real.log_nonneg (le_max_left 1 _)).trans (hc 0 0))
    nlinarith [(by positivity : (0 : ℝ) ≤ a * N)]
  refine le_of_number_field_ring_hom_lem_2 _ (by positivity) fun φ => ?_
  rw [show ((y : 𝓞 F) : F) = s * (x : F) ^ a from hy, map_mul, map_pow]
  rw [eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hF.monic.coeff_natDegree.symm.trans
    (congrArg _ hF.deg) |>.symm, map_one, one_mul] at h_step_41509
  have hφ := congrArg φ h_step_41509
  simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
  refine norm_le_of_complex_lem_113 hN (by positivity)
    (fun i => φ (MvPolynomial.eval ![(x : F), (z : F)] ((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).coeff i))) _
    (fun i hi => ?_) (by rw [add_comm]; exact hφ)
  refine (mvpoly_norm_le_of_number_field_lem_2 (hF.hom i hi.le) (Real.exp_pos Λ).le hM (hΛ i) _ φ (h_step_12914 φ)).trans ?_
  obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
  have h1 : ((a * (N - i) : ℕ) : ℝ) + 1 ≤ a * N + 1 := by
    gcongr
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc (((a * (N - i) : ℕ) : ℝ) + 1) * Real.exp Λ * M ^ (a * (N - i))
      ≤ (a * N + 1) * Real.exp Λ * M ^ (a * (N - i)) := by gcongr
    _ ≤ ((a * N + 1) * Real.exp Λ) ^ (N - i) * (M ^ a) ^ (N - i) := by
        rw [← pow_mul]
        gcongr
        rw [hk]
        exact le_self_pow₀ he k.succ_ne_zero
    _ = ((a * N + 1) * Real.exp Λ * M ^ a) ^ (N - i) := by rw [← mul_pow]

end

end aux_sym_4781.AuxNs6255
