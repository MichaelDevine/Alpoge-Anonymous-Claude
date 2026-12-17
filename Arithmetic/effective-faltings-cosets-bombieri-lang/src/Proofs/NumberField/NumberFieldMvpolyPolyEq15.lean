import Proofs.NumberField.NumberFieldMvpolyPolyEq5

noncomputable section
namespace aux_sym_5167.D.AuxNs6790
open NumberField Polynomial Module

theorem aux_sym_7882 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ c.support) : m 0 + m 1 = n := by
  have h := hc (MvPolynomial.mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem aux_le_lem_8643 {K : Type} [Field K] {c : MvPolynomial (Fin 2) K} {n : ℕ} (hc : c.IsHomogeneous n) :
    c.support.card ≤ n + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => m 0) (s := c.support) (t := Finset.range (n + 1))
    (by
      intro m hm
      have := aux_sym_7882 hc hm
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
    (by
      intro m₁ hm₁ m₂ hm₂ he
      have h₁ := aux_sym_7882 hc hm₁
      have h₂ := aux_sym_7882 hc hm₂
      simp only at he
      ext i
      fin_cases i
      · exact he
      · simp only [Fin.mk_one, Fin.isValue]
        omega)
  simpa using h

theorem mvpoly_norm_le_of_number_field_lem_2 {K : Type} [Field K] [NumberField K] {c : MvPolynomial (Fin 2) K} {n : ℕ}
    (hc : c.IsHomogeneous n) {B M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M) (h_step_36023 : ∀ m, house (c.coeff m) ≤ B)
    (v : Fin 2 → K) (φ : K →+* ℂ) (aux_sym_6589 : ∀ i, ‖φ (v i)‖ ≤ M) :
    ‖φ (MvPolynomial.eval v c)‖ ≤ (n + 1) * B * M ^ n := by
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h_step_12338 : ∀ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ B * M ^ n := by
    intro m hm
    have aux_sym_8921 : ∑ i ∈ m.support, m i = n := by
      have h := hc (MvPolynomial.mem_support_iff.mp hm)
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
      simpa only [Finsupp.sum] using h
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_mul ((aux_sym_5167.F.NumberFieldFinrankNs4.aux_sym_10707 _ φ).trans (h_step_36023 m)) ?_
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
    calc ∏ i ∈ m.support, ‖φ (v i ^ m i)‖ ≤ ∏ i ∈ m.support, M ^ m i := by
          gcongr with i
          rw [map_pow, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_6589 i) _
      _ = M ^ n := by rw [Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  calc ∑ m ∈ c.support, ‖φ (c.coeff m * ∏ i ∈ m.support, v i ^ m i)‖ ≤ ∑ _m ∈ c.support, B * M ^ n :=
        Finset.sum_le_sum h_step_12338
    _ = c.support.card * (B * M ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) * (B * M ^ n) := by
        gcongr
        exact_mod_cast aux_le_lem_8643 hc
    _ = (n + 1) * B * M ^ n := by ring

theorem mvpoly_eval_eq_lem_36 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (auxDef_1973 G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  unfold auxDef_1973
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
  fin_cases i <;> simp

theorem mvpoly_le_lem_230 {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a) {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) : (auxDef_1973 G).totalDegree ≤ a * N := by
  unfold auxDef_1973
  rw [eval₂_eq_sum_range, hG.deg]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
  have aux_sym_11024 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.hom i aux_sym_11024).totalDegree_le
  have h2 : ((MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by
      rw [MvPolynomial.totalDegree_X]; omega)
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_11024
    rw [Nat.add_sub_cancel_left]
    nlinarith
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 ⊢
  omega

theorem card_sum_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {B : ℝ}
    (h : ∀ i ∈ s, house ((f i : 𝓞 F) : F) ≤ B) : house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ s.card * B := by
  have hc : (((∑ i ∈ s, f i : 𝓞 F)) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [hc]
  refine (aux_sym_5167.F.sum_le_of_number_field_finset_lem _ _).trans ?_
  calc ∑ i ∈ s, house ((f i : 𝓞 F) : F) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum h
    _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem mvpoly_coeff_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {P : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ m, house ((P.coeff m : 𝓞 F) : F) ≤ B) (i : ℕ) (μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.rename ![(0 : Fin 5), 2] P * MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F) : F) ≤ B := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs with hle
  · rw [mul_one]
    have hinj : Function.Injective (![(0 : Fin 5), 2]) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
    by_cases hex : ∃ u : Fin 2 →₀ ℕ, u.mapDomain ![(0 : Fin 5), 2] = μ - Finsupp.single 1 i
    · obtain ⟨u, hu⟩ := hex
      rw [← hu, MvPolynomial.coeff_rename_mapDomain _ hinj]
      exact hP u
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ (fun u hu => absurd ⟨u, hu⟩ hex)]
      simp [NumberField.house, hB]
  · simp [NumberField.house, hB]

theorem coeff_le_of_number_field_mvpoly_lem {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : AuxNs6769 a N G) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ B)
    (μ : Fin 5 →₀ ℕ) : house (((auxDef_1973 G).coeff μ : 𝓞 F) : F) ≤ (N + 1) * B := by
  have hsum : auxDef_1973 G = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) * MvPolynomial.X 1 ^ i := by
    unfold auxDef_1973
    rw [eval₂_eq_sum_range, hG.deg]
    rfl
  rw [hsum, MvPolynomial.coeff_sum]
  have h_step_12338 : ∀ i ∈ Finset.range (N + 1), house ((((MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i) *
      MvPolynomial.X 1 ^ i).coeff μ : 𝓞 F)) : F) ≤ B := by
    intro i _
    exact mvpoly_coeff_le_of_number_field_lem hB (hc i) i μ
  have := card_sum_le_of_number_field_lem _ _ h_step_12338
  rw [Finset.card_range] at this
  exact_mod_cast this
theorem aux_le_lem_9123 {F : Type} [Field F] [NumberField F] (u v : F) : house (u - v) ≤ house u + house v := by
  calc house (u - v) ≤ house u + house (-v) := by rw [sub_eq_add_neg]; exact house_add_le _ _
    _ = house u + house v := by simp only [NumberField.house, map_neg, norm_neg]


section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

theorem exp_eq_lem_22 (v : 𝓞 F) : max 1 (house (v : F)) = Real.exp (aux_sym_5167.aux_sym_349.aux_sym_2211 v) := by
  unfold aux_sym_5167.aux_sym_349.aux_sym_2211
  rw [Real.exp_log (by positivity)]

theorem exp_le_lem_274 (v : 𝓞 F) : house (v : F) ≤ Real.exp (aux_sym_5167.aux_sym_349.aux_sym_2211 v) :=
  (exp_eq_lem_22 v) ▸ le_max_right _ _

theorem aux_le_lem_2355 (v : 𝓞 F) {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : aux_sym_5167.aux_sym_349.aux_sym_2211 v ≤ b := by
  unfold aux_sym_5167.aux_sym_349.aux_sym_2211
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem exp_sqrt_le_of_log_lem_2 {d : ℕ} {D Y : ℝ} (hD : 1 ≤ |D|) (hY : 1 + Real.log |D| ≤ Y) :
    (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
  have hl : 0 ≤ Real.log |D| := Real.log_nonneg hD
  have h_step_40752 : 1 ≤ Y := by linarith
  have hs : Real.sqrt |D| ≤ |D| := by
    have h1 := Real.sq_sqrt (le_trans zero_le_one hD)
    have h2 := Real.sqrt_nonneg |D|
    nlinarith
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have aux_sym_5187 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_step_38452 : (2 : ℝ) ^ d ≤ Real.exp d := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) he1 d
  have h_step_35120 : |D| = Real.exp (Real.log |D|) := (Real.exp_log (by linarith)).symm
  have hM : Real.sqrt |D| * 2 ^ d + 2 ≤ Real.exp (d + 2 + Real.log |D|) := by
    have h1 : Real.sqrt |D| * 2 ^ d ≤ Real.exp (Real.log |D| + d) := by
      rw [Real.exp_add, ← h_step_35120]
      exact mul_le_mul hs h_step_38452 (by positivity) (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (Real.log |D| + d) := Real.one_le_exp (by positivity)
    calc Real.sqrt |D| * 2 ^ d + 2 ≤ 3 * Real.exp (Real.log |D| + d) := by linarith
      _ ≤ Real.exp 2 * Real.exp (Real.log |D| + d) := by gcongr
      _ = Real.exp (d + 2 + Real.log |D|) := by rw [← Real.exp_add]; ring_nf
  have h_step_55317 : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  calc (d : ℝ) * (Real.sqrt |D| * 2 ^ d + 2) ^ d ≤ Real.exp d * Real.exp (d + 2 + Real.log |D|) ^ d := by
        gcongr
    _ = Real.exp (d + d * (d + 2 + Real.log |D|)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by
        apply Real.exp_le_exp.2
        have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have h1 := mul_le_mul_of_nonneg_left hY (sq_nonneg ((d : ℝ) + 2))
        have h2 := mul_nonneg hl (add_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) (by positivity : (0 : ℝ) ≤ 3 * d + 4))
        nlinarith

theorem finrank_exp_le_of_ideal_lem (x z m : 𝓞 F) (hx : x ≠ 0) {h Y : ℝ} (hh : 0 ≤ h)
    (hY : 1 + Real.log |(discr F : ℝ)| ≤ Y) (hxh : house (x : F) ≤ Real.exp (h + Y))
    (h_step_20032 : house (z : F) ≤ Real.exp (h + 2 * Y)) (h_step_20972 : house (m : F) ≤ Real.exp (finrank ℚ F * Y))
    (hN : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)|)
    (hm : m ∈ Ideal.span {z, x}) :
    ∃ u₁ aux_sym_2424 : 𝓞 F, u₁ * x + aux_sym_2424 * z = m ∧
      house (aux_sym_2424 : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 1) * Y) ∧
      house (u₁ : F) ≤ Real.exp (h + (((finrank ℚ F : ℝ) + 2) ^ 2 + 2 * finrank ℚ F + 4) * Y) := by
  set d := finrank ℚ F with hd
  have aux_sym_1538 : 1 ≤ d := Module.finrank_pos
  have h_step_47959 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have h_step_40752 : 1 ≤ Y := by linarith
  obtain ⟨v₂, v₁, aux_sym_6589⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨q, hq⟩ := finrank_sqrt_le_of_number_field_lem x v₂ hx
  have hu₂ : house ((v₂ - q * x : 𝓞 F) : F) ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) := by
    have hc := exp_sqrt_le_of_log_lem_2 (d := d) hD hY
    calc house ((v₂ - q * x : 𝓞 F) : F) ≤ house (x : F) * (d * (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d) := hq
      _ ≤ Real.exp (h + Y) * Real.exp (((d : ℝ) + 2) ^ 2 * Y) := by gcongr
      _ = Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) := by rw [← Real.exp_add]; ring_nf
  refine ⟨v₁ + q * z, v₂ - q * x, by rw [← aux_sym_6589]; ring, hu₂, ?_⟩
  · set aux_sym_2424 := v₂ - q * x
    set u₁ := v₁ + q * z
    have hrel : ((u₁ : 𝓞 F) : F) * x = (m : F) - (aux_sym_2424 : F) * z := by
      have : u₁ * x = m - aux_sym_2424 * z := by rw [← aux_sym_6589]; ring
      exact_mod_cast congrArg (fun w : 𝓞 F => (w : F)) this
    set A : ℝ := 2 * h + (((d : ℝ) + 2) ^ 2 + 3) * Y
    have aux_sym_8200 : house ((u₁ : F) * x) ≤ 2 * Real.exp A := by
      rw [hrel]
      have h1 : house ((m : F) - (aux_sym_2424 : F) * z) ≤ house (m : F) + house (aux_sym_2424 : F) * house (z : F) := by
        calc house ((m : F) - (aux_sym_2424 : F) * z) ≤ house (m : F) + house (-((aux_sym_2424 : F) * z)) := by
              rw [sub_eq_add_neg]; exact house_add_le _ _
          _ = house (m : F) + house ((aux_sym_2424 : F) * z) := by simp only [NumberField.house, map_neg, norm_neg]
          _ ≤ house (m : F) + house (aux_sym_2424 : F) * house (z : F) := by gcongr; exact house_mul_le _ _
      have h2 : house (m : F) ≤ Real.exp A := h_step_20972.trans (Real.exp_le_exp.2 (by
        have : (d : ℝ) ≤ ((d : ℝ) + 2) ^ 2 + 3 := by nlinarith
        nlinarith))
      have h3 : house (aux_sym_2424 : F) * house (z : F) ≤ Real.exp A := by
        calc house (aux_sym_2424 : F) * house (z : F) ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 1) * Y) * Real.exp (h + 2 * Y) :=
              mul_le_mul hu₂ h_step_20032 (house_nonneg _) (Real.exp_pos _).le
          _ = Real.exp A := by rw [← Real.exp_add]; congr 1; ring
      linarith
    have h_step_54988 : max 1 (house (x : F)) ^ (d - 1) ≤ Real.exp (((d : ℝ) - 1) * (h + Y)) := by
      have : max 1 (house (x : F)) ≤ Real.exp (h + Y) := max_le (Real.one_le_exp (by linarith)) hxh
      calc max 1 (house (x : F)) ^ (d - 1) ≤ Real.exp (h + Y) ^ (d - 1) := by gcongr
        _ = Real.exp (((d : ℝ) - 1) * (h + Y)) := by
            rw [← Real.exp_nat_mul, Nat.cast_sub aux_sym_1538, Nat.cast_one]
    refine aux_sym_5167.F.NumberFieldFinrankNs4.aux_decl_267 _ (Real.exp_pos _).le fun φ => ?_
    have key := finrank_norm_le_of_number_field_lem_3 (u₁ : F) x φ
    have h_step_7190 : 0 < Real.exp ((d : ℝ) * h - d) := Real.exp_pos _
    have hbound : ‖φ (u₁ : F)‖ * Real.exp ((d : ℝ) * h - d) ≤
        2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) :=
      calc ‖φ (u₁ : F)‖ * Real.exp ((d : ℝ) * h - d) ≤ ‖φ (u₁ : F)‖ * |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
            gcongr
        _ ≤ house ((u₁ : F) * x) * max 1 (house (x : F)) ^ (d - 1) := key
        _ ≤ 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) :=
            mul_le_mul aux_sym_8200 h_step_54988 (by positivity) (by positivity)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hfin : 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) ≤
        Real.exp (h + (((d : ℝ) + 2) ^ 2 + 2 * d + 4) * Y) * Real.exp ((d : ℝ) * h - d) := by
      calc 2 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) ≤
            Real.exp 1 * Real.exp A * Real.exp (((d : ℝ) - 1) * (h + Y)) := by gcongr
        _ = Real.exp (1 + A + ((d : ℝ) - 1) * (h + Y)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (h + (((d : ℝ) + 2) ^ 2 + 2 * d + 4) * Y + ((d : ℝ) * h - d)) := by
            apply Real.exp_le_exp.2
            simp only [A]
            nlinarith
        _ = _ := by rw [Real.exp_add]
    have := hbound.trans hfin
    exact le_of_mul_le_mul_right this h_step_7190

end AuxNs6858

theorem of_mvpoly_lem_80 {F : Type} [Field F] [NumberField F] {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : AuxNs6769 a N aux_sym_5294) : AuxNs781 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]; exact (hG.hom i hi).map _⟩

theorem mvpoly_alg_hom_of_number_field_lem_2 {F : Type} [Field F] [NumberField F] (x z : 𝓞 F) :
    (algebraMap (𝓞 F) F).comp (MvPolynomial.eval ![x, z]) =
      (MvPolynomial.eval ![(x : F), (z : F)]).comp (MvPolynomial.map (algebraMap (𝓞 F) F)) :=
  MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp)

theorem mvpoly_exp_eq_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] {a N : ℕ} {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : AuxNs6769 a N aux_sym_5294) (hN : 1 ≤ N) {Λ : ℝ}
    (hc : ∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) {s t : F}
    (aux_sym_2202 : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t]) s = 0) (x z : 𝓞 F) (hzx : (z : F) = t * x)
    {M : ℝ} (hM : 1 ≤ M) (h_step_42628 : house (x : F) ≤ M) (h_step_52167 : house (z : F) ≤ M) :
    ∃ y : 𝓞 F, (y : F) = s * (x : F) ^ a ∧ aux_sym_5294.eval₂ (MvPolynomial.eval ![x, z]) y = 0 ∧
      house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * M ^ a) := by
  have hF := of_mvpoly_lem_80 hG
  have h_step_41509 := mvpoly_eval_eq_zero_lem_2 hF (x : F) aux_sym_2202
  have aux_sym_6589 : (![(x : F), (x : F) * t] : Fin 2 → F) = ![(x : F), (z : F)] := by rw [hzx, mul_comm]
  rw [aux_sym_6589] at h_step_41509
  have hcomm := mvpoly_alg_hom_of_number_field_lem_2 x z
  have hint : IsIntegral (𝓞 F) (s * (x : F) ^ a) := by
    refine ⟨aux_sym_5294.map (MvPolynomial.eval ![x, z]), hG.monic.map _, ?_⟩
    rw [eval₂_map, hcomm, ← eval₂_map]
    exact h_step_41509
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, hy, ?_, ?_⟩
  · apply IsFractionRing.injective (𝓞 F) F
    rw [map_zero, Polynomial.hom_eval₂, hcomm, ← eval₂_map, hy]
    exact h_step_41509
  · have hΛ : ∀ i m, house ((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).coeff i |>.coeff m) ≤ Real.exp Λ := by
      intro i m
      rw [coeff_map, MvPolynomial.coeff_map]
      have h1 := hc i m
      rw [Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    have h_step_12914 : ∀ φ : F →+* ℂ, ∀ j, ‖φ ((![(x : F), (z : F)] : Fin 2 → F) j)‖ ≤ M := by
      intro φ j
      fin_cases j
      · exact (aux_sym_5167.F.NumberFieldFinrankNs4.aux_sym_10707 _ φ).trans h_step_42628
      · exact (aux_sym_5167.F.NumberFieldFinrankNs4.aux_sym_10707 _ φ).trans h_step_52167
    have he : 1 ≤ Real.exp Λ * ((a * N + 1 : ℝ)) := by
      have := Real.one_le_exp (le_trans (Real.log_nonneg (le_max_left 1 _)) (hc 0 0))
      nlinarith [(by positivity : (0 : ℝ) ≤ a * N)]
    have hy' : ((y : 𝓞 F) : F) = s * (x : F) ^ a := hy
    refine aux_sym_5167.F.NumberFieldFinrankNs4.aux_decl_267 _ (by positivity) fun φ => ?_
    rw [hy', map_mul, map_pow]
    rw [eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ] at h_step_41509
    have hlead : (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).coeff N = 1 := by
      have := hF.monic.coeff_natDegree
      rwa [hF.deg] at this
    rw [hlead, map_one, one_mul] at h_step_41509
    have hφ := congrArg φ h_step_41509
    rw [map_add, map_sum, map_zero, map_pow] at hφ
    simp only [map_mul, map_pow] at hφ
    refine norm_le_of_complex_lem_113 hN (by positivity)
      (fun i => φ (MvPolynomial.eval ![(x : F), (z : F)] ((numberFieldMvpolyAlgHomDef_10 aux_sym_5294).coeff i))) _ (fun i hi => ?_)
      (by rw [add_comm]; exact hφ)
    have hb := mvpoly_norm_le_of_number_field_lem_2 (hF.hom i hi.le) (Real.exp_pos Λ).le hM (hΛ i) _ φ (h_step_12914 φ)
    refine hb.trans ?_
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    have h1 : ((a * (N - i) : ℕ) : ℝ) + 1 ≤ a * N + 1 := by
      have : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact_mod_cast Nat.add_le_add_right this 1
    calc (((a * (N - i) : ℕ) : ℝ) + 1) * Real.exp Λ * M ^ (a * (N - i))
        ≤ ((a * N + 1) * Real.exp Λ) * M ^ (a * (N - i)) := by
          gcongr
      _ ≤ ((a * N + 1) * Real.exp Λ) ^ (N - i) * (M ^ a) ^ (N - i) := by
          rw [← pow_mul]
          gcongr
          rw [hk]
          exact le_self_pow₀ (by linarith) (by omega)
      _ = ((a * N + 1) * Real.exp Λ * M ^ a) ^ (N - i) := by rw [← mul_pow]

end aux_sym_5167.D.AuxNs6790
