module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly56

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs2153
open AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma aux_eq_lem_13787 (hV : AuxNs1781) {O : aux_decl_252 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : aux_sym_42 O (x * z) = aux_sym_42 O x * aux_sym_42 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma aux_eq_lem_6180 (hV : AuxNs1781) {O : aux_decl_252 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : aux_sym_42 O (x - z) = aux_sym_42 O x - aux_sym_42 O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma poly_eq_lem_140 {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = auxDef_8561 t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [auxDef_8561]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [auxDef_8561]⟩
  | algebraMap c => exact ⟨C (C c), by simp [auxDef_8561]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [auxDef_8561]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [auxDef_8561]⟩

omit [NumberField F] in
lemma exists_of_poly_lem_6 (A B : F[X][X]) : ∃ d, auxDef_682 A d ∧ auxDef_682 B d := by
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
lemma poly_eq_of_derivation_lem {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (auxDef_8561 t y w) = auxDef_8561 t y w' + auxDef_8561 t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [auxDef_8561, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [auxDef_8561, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma poly_eq_lem_45 (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set aux_sym_4203 := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - aux_sym_4203.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : aux_sym_4203.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ aux_sym_4203 := by rw [dvd_iff_isRoot]; exact hb
  have aux_sym_5060 : aux_sym_4203.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← aux_sym_5060, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma poly_alg_hom_ne_zero_lem_4 (hV : AuxNs1781) {P : F[X][X]} {t y : K}
    (hM : AuxNs6188 P t y) {O : aux_decl_252 F K} (h_step_38711 : t ∈ O.1) (h_step_33697 : y ∈ O.1)
    (hs : aux_sym_42 O (auxDef_8561 t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, auxDef_8561 t y w = (t - algebraMap F K (aux_sym_42 O t)) ^ k * o →
      ∃ u v : F[X][X], aux_sym_42 O (auxDef_8561 t y v) ≠ 0 ∧
        auxDef_8561 t y w * auxDef_8561 t y v = (t - algebraMap F K (aux_sym_42 O t)) ^ k * auxDef_8561 t y u := by
  set a := aux_sym_42 O t with ha
  set b := aux_sym_42 O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have h_step_55849 : t - algebraMap F K a ∈ O.1 := sub_mem h_step_38711 (hcst a)
  have h_step_31128 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_step_28715 : aux_sym_42 O (t - algebraMap F K a) = 0 := by
    rw [aux_eq_lem_6180 hV h_step_38711 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have aux_sym_398 : ∀ w : F[X][X], auxDef_8561 t y w ∈ O.1 ∧
      aux_sym_42 O (auxDef_8561 t y w) = w.evalEval a b := fun w => eq_of_poly_lem_303 hV h_step_38711 h_step_33697 w
  have hP0 : auxDef_8561 t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := poly_eq_lem_45 a b P (by
    rw [← (aux_sym_398 P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have h_step_27743 : aux_sym_42 O (auxDef_8561 t y p₂) ≠ 0 := by
    rw [(aux_sym_398 p₂).2, hp₂, ← (aux_sym_398 (derivative P)).2]
    exact hs
  have h_step_13452 : auxDef_8561 t y P = (t - algebraMap F K a) * auxDef_8561 t y p₁ +
      (y - algebraMap F K b) * auxDef_8561 t y p₂ := by
    conv_lhs => rw [hP]
    simp [auxDef_8561]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [auxDef_8561]⟩
    rw [(aux_sym_398 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (aux_sym_398 w).2, hw, aux_eq_lem_13787 hV (pow_mem h_step_55849 _) ho, pow_succ,
        aux_eq_lem_13787 hV (pow_mem h_step_55849 _) h_step_55849, h_step_28715]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := poly_eq_lem_45 a b w hwv
    have h_step_54012 : auxDef_8561 t y w = (t - algebraMap F K a) * auxDef_8561 t y w₁ +
        (y - algebraMap F K b) * auxDef_8561 t y w₂ := by
      conv_lhs => rw [hw']
      simp [auxDef_8561]
    have key : (t - algebraMap F K a) * auxDef_8561 t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * auxDef_8561 t y p₂)) := by
      have e1 : auxDef_8561 t y (w₁ * p₂ - w₂ * p₁) = auxDef_8561 t y w₁ * auxDef_8561 t y p₂ -
          auxDef_8561 t y w₂ * auxDef_8561 t y p₁ := by simp [auxDef_8561]
      rw [e1]
      linear_combination (-(auxDef_8561 t y p₂)) * h_step_54012 + (auxDef_8561 t y w₂) * h_step_13452 -
        (auxDef_8561 t y w₂) * hP0 + (auxDef_8561 t y p₂) * hw
    obtain ⟨u, v, aux_sym_6589, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * auxDef_8561 t y p₂)
      (mul_mem ho (aux_sym_398 p₂).1) (mul_left_cancel₀ h_step_31128 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : auxDef_8561 t y (p₂ * v) = auxDef_8561 t y p₂ * auxDef_8561 t y v := by simp [auxDef_8561]
      rw [e2, aux_eq_lem_13787 hV (aux_sym_398 p₂).1 (aux_sym_398 v).1]
      exact mul_ne_zero h_step_27743 aux_sym_6589
    · have e2 : auxDef_8561 t y (p₂ * v) = auxDef_8561 t y p₂ * auxDef_8561 t y v := by simp [auxDef_8561]
      have e1 : auxDef_8561 t y (w₁ * p₂ - w₂ * p₁) = auxDef_8561 t y w₁ * auxDef_8561 t y p₂ -
          auxDef_8561 t y w₂ * auxDef_8561 t y p₁ := by simp [auxDef_8561]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (auxDef_8561 t y p₂ * auxDef_8561 t y v) * h_step_54012 -
        (auxDef_8561 t y w₂ * auxDef_8561 t y v) * h_step_13452 + (auxDef_8561 t y w₂ * auxDef_8561 t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma mem_of_derivation_poly_lem_4 (hV : AuxNs1781) {P : F[X][X]} {t y : K} (hM : AuxNs6188 P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : aux_decl_252 F K} (h_step_38711 : t ∈ O.1) (h_step_33697 : y ∈ O.1)
    (hs : aux_sym_42 O (auxDef_8561 t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := aux_sym_42 O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have aux_sym_398 : ∀ w : F[X][X], auxDef_8561 t y w ∈ O.1 ∧
      aux_sym_42 O (auxDef_8561 t y w) = w.evalEval a (aux_sym_42 O y) := fun w => eq_of_poly_lem_303 hV h_step_38711 h_step_33697 w
  have h_step_31128 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have h_step_12033 : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := poly_eq_of_derivation_lem (y := y) hD P
    have hP0 : auxDef_8561 t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (aux_lem_11335 hV (aux_sym_398 (derivative P)).1 hs).1
    have aux_sym_8036 : auxDef_8561 t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(auxDef_8561 t y P') * (auxDef_8561 t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (aux_sym_398 P').1) hinv
  have h_step_42601 : ∀ w : F[X][X], D (auxDef_8561 t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := poly_eq_of_derivation_lem (y := y) hD w
    rw [hw']
    exact add_mem (aux_sym_398 w').1 (mul_mem (aux_sym_398 _).1 h_step_12033)
  have aux_sym_8343 : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 aux_sym_8343
  obtain ⟨u₀, rfl⟩ := poly_eq_lem_140 hr
  obtain ⟨v₀, rfl⟩ := poly_eq_lem_140 hs'
  by_cases hv₀ : auxDef_8561 t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, h_step_28935, h_step_35170⟩ := exists_of_poly_lem_6 P v₀
  obtain ⟨V, R, hR, -, h_step_41774⟩ := poly_aeval_ne_zero_lem_21 hM h_step_28935 h_step_35170 hv₀
  obtain ⟨R₁, hR₁, h_step_22107⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have h_step_10345 : R₁.eval a ≠ 0 := by
    intro h
    exact h_step_22107 (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := auxDef_8561 t y u₀ / auxDef_8561 t y v₀ with h_step_21895
  have hfR : auxDef_8561 t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : auxDef_8561 t y (u₀ * V) = auxDef_8561 t y u₀ * auxDef_8561 t y V := by simp [auxDef_8561]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, h_step_21895]
    field_simp
    linear_combination (auxDef_8561 t y u₀) * h_step_41774 + (auxDef_8561 t y u₀) * e2
  have h_step_5922 : aeval t R₁ ∈ O.1 := by
    have := (aux_sym_398 (C R₁)).1
    simpa [auxDef_8561] using this
  obtain ⟨u, v, aux_sym_6589, huv⟩ := poly_alg_hom_ne_zero_lem_4 hV hM h_step_38711 h_step_33697 hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf h_step_5922) hfR
  set q := auxDef_8561 t y (C R₁ * v) with hq
  have h_step_12378 : q = aeval t R₁ * auxDef_8561 t y v := by rw [hq]; simp [auxDef_8561]
  have hqv : aux_sym_42 O q ≠ 0 := by
    rw [(aux_sym_398 _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (aux_sym_398 v).2]
    exact mul_ne_zero h_step_10345 aux_sym_6589
  have hfq : f * q = auxDef_8561 t y u := by
    rw [hfR] at huv
    rw [h_step_12378]
    apply mul_left_cancel₀ (pow_ne_zero m h_step_31128)
    linear_combination huv
  have h_step_44071 := (aux_lem_11335 hV (aux_sym_398 _).1 hqv).1
  have aux_sym_2439 : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (auxDef_8561 t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (h_step_42601 u) (mul_mem hf (h_step_42601 _))) h_step_44071

end AuxNs3019.AuxNs6255.AuxNs2153
