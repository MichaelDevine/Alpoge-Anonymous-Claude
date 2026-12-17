import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe16

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (i : K →+* aux_sym_4014)
  {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω)

def AuxNs400.aux_sym_2280 (c : Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014) : Ω :=
  C.aux_decl_178 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) C.t y (.C M.Δ))

private theorem aux_le_lem_4383 (v : aux_sym_9762 Ω) (a : aux_sym_4014) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem aeval_le_lem (v : aux_sym_9762 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : aux_sym_4014[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (aux_le_lem_4383 v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem aux_le_lem_10020 {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap aux_sym_4014 Ω b) + algebraMap aux_sym_4014 Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [aux_sym_6589.2, exp_le_one_iff]
    omega
  · have := aux_le_lem_4383 v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem poly_exp_le_lem_4 {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e)
    {P : aux_sym_4014[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap aux_sym_4014 Ω (Q.eval b) +
      (C.t - algebraMap aux_sym_4014 Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap aux_sym_4014 Ω b) * aeval C.t S) < v.1 (algebraMap aux_sym_4014 Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, aux_sym_6589.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (aeval_le_lem v (aux_le_lem_10020 C aux_sym_6589) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := aux_sym_6589.1
          omega
  have h_step_40429 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, aux_sym_6589.2, h_step_40429, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem poly_alg_hom_lem (P : (𝓞 K)[X]) (t z : Ω) :
    aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [aux_sym_42, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem alg_hom_eval_eq_zero_of_poly_lem_3 {b : aux_sym_4014} (hb : aux_sym_42 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [aux_sym_42, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | aux_sym_1930
  · simp at this
  · exact (pow_eq_zero_iff aux_sym_1930.ne').mp this

private theorem alg_hom_eval_ne_zero_of_poly_lem_2 {b : aux_sym_4014} (hb : aux_sym_42 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (alg_hom_eval_eq_zero_of_poly_lem_3 M i hb)

private theorem aux_lem_5236 (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014) :
    M.aux_sym_2280 i C y (c + c') = M.aux_sym_2280 i C y c + M.aux_sym_2280 i C y c' := by
  simp only [AuxNs400.aux_sym_2280, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.aux_eq_lem_2569 _ _ _ _ _

private theorem aux_eq_lem_8305 (a : aux_sym_4014) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014) :
    M.aux_sym_2280 i C y (a • c) = a • M.aux_sym_2280 i C y c := by
  simp only [AuxNs400.aux_sym_2280, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.aux_eq_lem_3765 _ _ _ _ _

private theorem aux_le_lem_5864 (h_step_50015 : auxDef_14189) (hPK : polyExpAevalDef) (hU : AuxNs6724)
    (hg : M.AuxNs4317 i C y) {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014) : v.1 (M.aux_sym_2280 i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg aux_sym_6589 he
  have ht := aux_le_lem_10020 C aux_sym_6589
  have hy := C.aux_le_lem_4310 ht (M.aux_lem_31174 i C y hg)
  have h_step_30757 : e ≤ δ := ((h_step_50015 Ω C).2.1 v b e aux_sym_6589).trans (M.aux_le_lem_7863 i C y hg).2
  unfold AuxNs400.aux_sym_2280
  rw [poly_alg_hom_lem i M.R, poly_alg_hom_lem i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ aux_sym_6589 h_step_30757 (alg_hom_eval_eq_zero_of_poly_lem_3 M i hb)
      (alg_hom_eval_ne_zero_of_poly_lem_2 M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h_step_36501 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, aux_sym_1515⟩ := poly_exp_le_lem_4 C aux_sym_6589 h_step_36501
  have aux_sym_8921 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul h_step_30757 (hm.trans (natDegree_map_le.trans aux_sym_8921))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (aux_le_lem_4383 v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, aux_sym_1515, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem AuxNs400.submodule_exp_ne_lem (h_step_50015 : auxDef_14189) (h_step_6363 : auxDef_9075) (hPK : polyExpAevalDef)
    (hU : AuxNs6724) (hg : M.AuxNs4317 i C y) {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ} (aux_sym_6589 : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule aux_sym_4014 (Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.aux_sym_2280 i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg aux_sym_6589 he
  have h_step_30757 : e ≤ δ := ((h_step_50015 Ω C).2.1 v b e aux_sym_6589).trans (M.aux_le_lem_7863 i C y hg).2
  let W : Submodule aux_sym_4014 (Fin (2 * δ ^ 3 + 1) × Fin δ → aux_sym_4014) :=
    { carrier := {c | v.1 (C.d (M.aux_sym_2280 i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.aux_sym_2280 i C y (c + c'))) < _
        rw [aux_lem_5236, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := aux_eq_lem_8305 M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.aux_sym_2280 i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.aux_sym_2280 i C y (a • c))) < _
        rw [aux_eq_lem_8305, Derivation.map_smul]
        exact (aux_le_lem_4383 v a _).trans_lt hc }
  have hk₀ : v.1 (M.aux_sym_2280 i C y c₀) = exp (-1 : ℤ) := by
    unfold AuxNs400.aux_sym_2280
    rw [poly_alg_hom_lem i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ aux_sym_6589 h_step_30757 (alg_hom_eval_eq_zero_of_poly_lem_3 M i hb)
      (alg_hom_eval_ne_zero_of_poly_lem_2 M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have h_step_32837 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.aux_sym_2280 i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.exp_eq_lem_12 h_step_6363 aux_sym_6589 hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => h_step_32837 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.exp_le_lem_40 h_step_6363 aux_sym_6589
      (aux_le_lem_5864 M i C y h_step_50015 hPK hU hg aux_sym_6589 he c))
    (not_lt.mp fun h => hc h)

end aux_sym_4781.AuxNs4211
