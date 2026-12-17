import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe16

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

private lemma eval_le_of_valuation_poly_lem_2 {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma alg_hom_le_lem_20 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (v : aux_sym_9762 Ω)
    (a : aux_sym_4014) : v.1 (algebraMap aux_sym_4014 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma aux_le_lem_10206 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra aux_sym_4014 Ω] (v : aux_sym_9762 Ω) (i : K →+* aux_sym_4014) {t y : Ω} (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1)
    (P : (𝓞 K)[X][X]) : v.1 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) t y P) ≤ 1 :=
  eval_le_of_valuation_poly_lem_2 v.1 _ (fun p => eval_le_of_valuation_poly_lem_2 v.1 _
    (fun a => by simpa using alg_hom_le_lem_20 v (i a)) ht p) hy P

private lemma alg_hom_aeval_of_number_field_lem {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]
    (i : K →+* aux_sym_4014) (t y : Ω) (P : (𝓞 K)[X]) :
    aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [aux_sym_42, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma aux_le_lem_10020 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) {v : aux_sym_9762 Ω}
    {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap aux_sym_4014 Ω b) ≤ 1 := by
    rw [aux_sym_6589.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (alg_hom_le_lem_20 v b)

private lemma aeval_eq_lem_40 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) {v : aux_sym_9762 Ω}
    {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e) {Q : aux_sym_4014[X]} (hQ : Q.eval b ≠ 0) :
    v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap aux_sym_4014 Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, aux_sym_6589.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact eval_le_of_valuation_poly_lem_2 v.1 _ (alg_hom_le_lem_20 v) (aux_le_lem_10020 C aux_sym_6589) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := aux_sym_6589.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (i : K →+* aux_sym_4014)
  {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω)

theorem AuxNs400.alg_hom_lem_22 (h_step_50015 : auxDef_14189) (hPK : polyExpAevalDef) (hN : numberFieldRingHomAlgHomDef_12)
    (hg : M.AuxNs4317 i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : AuxNs302 A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin aux_sym_4014 {C.t})
      (C.aux_decl_178 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y A /
          aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.Δ))) := by
  refine (h_step_50015 Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, aux_sym_6589⟩ := (h_step_50015 Ω C).1 v hvt
  have he : e ≤ δ := ((h_step_50015 Ω C).2.1 v b e aux_sym_6589).trans (M.aux_le_lem_7863 i C y hg).2
  have hy : v.1 y ≤ 1 := C.aux_le_lem_4310 hvt (M.aux_lem_31174 i C y hg)
  set j : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with hj
  have h_step_36501 : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have h_step_38616 : v.1 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.Δ)) = exp (-((e * m : ℕ) : ℤ)) := by
    rw [alg_hom_aeval_of_number_field_lem, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, aux_sym_6589.2,
      aeval_eq_lem_40 C aux_sym_6589 (eval_divByMonic_pow_rootMultiplicity_ne_zero b h_step_36501), mul_one,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [alg_hom_aeval_of_number_field_lem i C.t y M.R, ← hj]
    have h_step_12408 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hPK Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ aux_sym_6589 he h_step_12408 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id aux_sym_4014) h_step_12408
    · rw [map_div₀, h_step_38616, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (aux_le_lem_10206 v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hN K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, h_step_38616, hm0]
    simpa using aux_le_lem_10206 v i hvt hy A'

end aux_sym_4781.AuxNs4211
