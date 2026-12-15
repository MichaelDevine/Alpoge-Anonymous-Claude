module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs908CombinatoricsGraph274

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs908
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma artin_galois_eq_lem_8766 (hV : SchemesCurvesNs258) {O : points_2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_2 O (x * z) = value_2 O x * value_2 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma artin_galois_eq_lem_3838 (hV : SchemesCurvesNs258) {O : points_2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : value_2 O (x - z) = value_2 O x - value_2 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma artin_galois_eq_lem_7450 {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = mvpolyPolyMvpolyDef_266 t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [mvpolyPolyMvpolyDef_266]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [mvpolyPolyMvpolyDef_266]⟩
  | algebraMap c => exact ⟨C (C c), by simp [mvpolyPolyMvpolyDef_266]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [mvpolyPolyMvpolyDef_266]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [mvpolyPolyMvpolyDef_266]⟩

omit [NumberField F] in
lemma coeff_nat_deg_sum_exists_lem (A B : F[X][X]) : ∃ d, DegreeLe A d ∧ DegreeLe B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma deriv_eq_lem_560 {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (mvpolyPolyMvpolyDef_266 t y w) = mvpolyPolyMvpolyDef_266 t y w' + mvpolyPolyMvpolyDef_266 t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [mvpolyPolyMvpolyDef_266, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [mvpolyPolyMvpolyDef_266, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma deriv_eq_lem_230 (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set coreArithmeticDef_1110 := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - coreArithmeticDef_1110.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : coreArithmeticDef_1110.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ coreArithmeticDef_1110 := by rw [dvd_iff_isRoot]; exact hb
  have mvpoly_poly_coeff_eq_lem_106 : coreArithmeticDef_1110.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma artin_galois_ne_zero_of_deriv_lem (hV : SchemesCurvesNs258) {P : F[X][X]} {t y : K}
    (hM : IsModel P t y) {O : points_2 F K} (h_mem_hyp_2992 : t ∈ O.1) (h_mem_hyp_2612 : y ∈ O.1)
    (hs : value_2 O (mvpolyPolyMvpolyDef_266 t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, mvpolyPolyMvpolyDef_266 t y w = (t - algebraMap F K (value_2 O t)) ^ k * o →
      ∃ u v : F[X][X], value_2 O (mvpolyPolyMvpolyDef_266 t y v) ≠ 0 ∧
        mvpolyPolyMvpolyDef_266 t y w * mvpolyPolyMvpolyDef_266 t y v = (t - algebraMap F K (value_2 O t)) ^ k * mvpolyPolyMvpolyDef_266 t y u := by
  set a := value_2 O t with ha
  set b := value_2 O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have h_step_hyp_63080 : t - algebraMap F K a ∈ O.1 := sub_mem h_mem_hyp_2992 (hcst a)
  have h_le_hyp_8702 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_step_hyp_32584 : value_2 O (t - algebraMap F K a) = 0 := by
    rw [artin_galois_eq_lem_3838 hV h_mem_hyp_2992 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w : F[X][X], mvpolyPolyMvpolyDef_266 t y w ∈ O.1 ∧
      value_2 O (mvpolyPolyMvpolyDef_266 t y w) = w.evalEval a b := fun w => combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 w
  have hP0 : mvpolyPolyMvpolyDef_266 t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := deriv_eq_lem_230 a b P (by
    rw [← (matrix_linear_eq_of_mvpoly_poly_lem_12 P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have h_step_hyp_31452 : value_2 O (mvpolyPolyMvpolyDef_266 t y p₂) ≠ 0 := by
    rw [(matrix_linear_eq_of_mvpoly_poly_lem_12 p₂).2, hp₂, ← (matrix_linear_eq_of_mvpoly_poly_lem_12 (derivative P)).2]
    exact hs
  have h_step_hyp_15226 : mvpolyPolyMvpolyDef_266 t y P = (t - algebraMap F K a) * mvpolyPolyMvpolyDef_266 t y p₁ +
      (y - algebraMap F K b) * mvpolyPolyMvpolyDef_266 t y p₂ := by
    conv_lhs => rw [hP]
    simp [mvpolyPolyMvpolyDef_266]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [mvpolyPolyMvpolyDef_266]⟩
    rw [(matrix_linear_eq_of_mvpoly_poly_lem_12 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (matrix_linear_eq_of_mvpoly_poly_lem_12 w).2, hw, artin_galois_eq_lem_8766 hV (pow_mem h_step_hyp_63080 _) ho, pow_succ,
        artin_galois_eq_lem_8766 hV (pow_mem h_step_hyp_63080 _) h_step_hyp_63080, h_step_hyp_32584]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := deriv_eq_lem_230 a b w hwv
    have h_step_hyp_61040 : mvpolyPolyMvpolyDef_266 t y w = (t - algebraMap F K a) * mvpolyPolyMvpolyDef_266 t y w₁ +
        (y - algebraMap F K b) * mvpolyPolyMvpolyDef_266 t y w₂ := by
      conv_lhs => rw [hw']
      simp [mvpolyPolyMvpolyDef_266]
    have key : (t - algebraMap F K a) * mvpolyPolyMvpolyDef_266 t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * mvpolyPolyMvpolyDef_266 t y p₂)) := by
      have e1 : mvpolyPolyMvpolyDef_266 t y (w₁ * p₂ - w₂ * p₁) = mvpolyPolyMvpolyDef_266 t y w₁ * mvpolyPolyMvpolyDef_266 t y p₂ -
          mvpolyPolyMvpolyDef_266 t y w₂ * mvpolyPolyMvpolyDef_266 t y p₁ := by simp [mvpolyPolyMvpolyDef_266]
      rw [e1]
      linear_combination (-(mvpolyPolyMvpolyDef_266 t y p₂)) * h_step_hyp_61040 + (mvpolyPolyMvpolyDef_266 t y w₂) * h_step_hyp_15226 -
        (mvpolyPolyMvpolyDef_266 t y w₂) * hP0 + (mvpolyPolyMvpolyDef_266 t y p₂) * hw
    obtain ⟨u, v, core_arithmetic_eq_lem_15176, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * mvpolyPolyMvpolyDef_266 t y p₂)
      (mul_mem ho (matrix_linear_eq_of_mvpoly_poly_lem_12 p₂).1) (mul_left_cancel₀ h_le_hyp_8702 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : mvpolyPolyMvpolyDef_266 t y (p₂ * v) = mvpolyPolyMvpolyDef_266 t y p₂ * mvpolyPolyMvpolyDef_266 t y v := by simp [mvpolyPolyMvpolyDef_266]
      rw [e2, artin_galois_eq_lem_8766 hV (matrix_linear_eq_of_mvpoly_poly_lem_12 p₂).1 (matrix_linear_eq_of_mvpoly_poly_lem_12 v).1]
      exact mul_ne_zero h_step_hyp_31452 core_arithmetic_eq_lem_15176
    · have e2 : mvpolyPolyMvpolyDef_266 t y (p₂ * v) = mvpolyPolyMvpolyDef_266 t y p₂ * mvpolyPolyMvpolyDef_266 t y v := by simp [mvpolyPolyMvpolyDef_266]
      have e1 : mvpolyPolyMvpolyDef_266 t y (w₁ * p₂ - w₂ * p₁) = mvpolyPolyMvpolyDef_266 t y w₁ * mvpolyPolyMvpolyDef_266 t y p₂ -
          mvpolyPolyMvpolyDef_266 t y w₂ * mvpolyPolyMvpolyDef_266 t y p₁ := by simp [mvpolyPolyMvpolyDef_266]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (mvpolyPolyMvpolyDef_266 t y p₂ * mvpolyPolyMvpolyDef_266 t y v) * h_step_hyp_61040 -
        (mvpolyPolyMvpolyDef_266 t y w₂ * mvpolyPolyMvpolyDef_266 t y v) * h_step_hyp_15226 + (mvpolyPolyMvpolyDef_266 t y w₂ * mvpolyPolyMvpolyDef_266 t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma artin_galois_mem_of_deriv_lem_2 (hV : SchemesCurvesNs258) {P : F[X][X]} {t y : K} (hM : IsModel P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : points_2 F K} (h_mem_hyp_2992 : t ∈ O.1) (h_mem_hyp_2612 : y ∈ O.1)
    (hs : value_2 O (mvpolyPolyMvpolyDef_266 t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := value_2 O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w : F[X][X], mvpolyPolyMvpolyDef_266 t y w ∈ O.1 ∧
      value_2 O (mvpolyPolyMvpolyDef_266 t y w) = w.evalEval a (value_2 O y) := fun w => combinatorics_graph_mem_lem_386 hV h_mem_hyp_2992 h_mem_hyp_2612 w
  have h_le_hyp_8702 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_step_hyp_13630 : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := deriv_eq_lem_560 (y := y) hD P
    have hP0 : mvpolyPolyMvpolyDef_266 t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (artin_galois_mem_lem_462 hV (matrix_linear_eq_of_mvpoly_poly_lem_12 (derivative P)).1 hs).1
    have coeff_ne_zero_of_val_lem : mvpolyPolyMvpolyDef_266 t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(mvpolyPolyMvpolyDef_266 t y P') * (mvpolyPolyMvpolyDef_266 t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (matrix_linear_eq_of_mvpoly_poly_lem_12 P').1) hinv
  have h_step_hyp_48150 : ∀ w : F[X][X], D (mvpolyPolyMvpolyDef_266 t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := deriv_eq_lem_560 (y := y) hD w
    rw [hw']
    exact add_mem (matrix_linear_eq_of_mvpoly_poly_lem_12 w').1 (mul_mem (matrix_linear_eq_of_mvpoly_poly_lem_12 _).1 h_step_hyp_13630)
  have matrix_eq_lem_2288 : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 matrix_eq_lem_2288
  obtain ⟨u₀, rfl⟩ := artin_galois_eq_lem_7450 hr
  obtain ⟨v₀, rfl⟩ := artin_galois_eq_lem_7450 hs'
  by_cases hv₀ : mvpolyPolyMvpolyDef_266 t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, h_eq_hyp_4996, h_eq_hyp_6104⟩ := coeff_nat_deg_sum_exists_lem P v₀
  obtain ⟨V, R, hR, -, h_step_hyp_47260⟩ := nat_deg_exists_lem_38 hM h_eq_hyp_4996 h_eq_hyp_6104 hv₀
  obtain ⟨R₁, hR₁, h_dvd_hyp_104⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have h_ne_zero_hyp_342 : R₁.eval a ≠ 0 := by
    intro h
    exact h_dvd_hyp_104 (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := mvpolyPolyMvpolyDef_266 t y u₀ / mvpolyPolyMvpolyDef_266 t y v₀ with h_step_hyp_24744
  have hfR : mvpolyPolyMvpolyDef_266 t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : mvpolyPolyMvpolyDef_266 t y (u₀ * V) = mvpolyPolyMvpolyDef_266 t y u₀ * mvpolyPolyMvpolyDef_266 t y V := by simp [mvpolyPolyMvpolyDef_266]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, h_step_hyp_24744]
    field_simp
    linear_combination (mvpolyPolyMvpolyDef_266 t y u₀) * h_step_hyp_47260 + (mvpolyPolyMvpolyDef_266 t y u₀) * e2
  have h_mem_hyp_492 : aeval t R₁ ∈ O.1 := by
    have := (matrix_linear_eq_of_mvpoly_poly_lem_12 (C R₁)).1
    simpa [mvpolyPolyMvpolyDef_266] using this
  obtain ⟨u, v, core_arithmetic_eq_lem_15176, huv⟩ := artin_galois_ne_zero_of_deriv_lem hV hM h_mem_hyp_2992 h_mem_hyp_2612 hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf h_mem_hyp_492) hfR
  set q := mvpolyPolyMvpolyDef_266 t y (C R₁ * v) with hq
  have h_step_hyp_14030 : q = aeval t R₁ * mvpolyPolyMvpolyDef_266 t y v := by rw [hq]; simp [mvpolyPolyMvpolyDef_266]
  have hqv : value_2 O q ≠ 0 := by
    rw [(matrix_linear_eq_of_mvpoly_poly_lem_12 _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (matrix_linear_eq_of_mvpoly_poly_lem_12 v).2]
    exact mul_ne_zero h_ne_zero_hyp_342 core_arithmetic_eq_lem_15176
  have hfq : f * q = mvpolyPolyMvpolyDef_266 t y u := by
    rw [hfR] at huv
    rw [h_step_hyp_14030]
    apply mul_left_cancel₀ (pow_ne_zero m h_le_hyp_8702)
    linear_combination huv
  have h_lt_hyp_1826 := (artin_galois_mem_lem_462 hV (matrix_linear_eq_of_mvpoly_poly_lem_12 _).1 hqv).1
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (mvpolyPolyMvpolyDef_266 t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (h_step_hyp_48150 u) (mul_mem hf (h_step_hyp_48150 _))) h_lt_hyp_1826

end Corollaries.Curves.ArtinGaloisNs908
