import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly93

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

omit [NumberField K] in
private lemma alg_hom_eq_zero_of_ring_hom_lem_2 (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (a : 𝓞 K) :
    aux_sym_8690.d ((((algebraMap aux_sym_4014 Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact aux_sym_8690.d.map_algebraMap _

omit [NumberField K] in
private lemma ring_hom_alg_hom_lem_6 (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (p : (𝓞 K)[X]) :
    aux_sym_8690.d (eval₂RingHom (((algebraMap aux_sym_4014 Ω).comp ι).comp (algebraMap (𝓞 K) K)) aux_sym_8690.t p) =
      eval₂RingHom (((algebraMap aux_sym_4014 Ω).comp ι).comp (algebraMap (𝓞 K) K)) aux_sym_8690.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, aux_sym_8690.fld_1546,
      alg_hom_eq_zero_of_ring_hom_lem_2, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma aux_eq_lem_4951 (P Q : (𝓞 K)[X][X]) : aux_decl_803 (P + Q) = aux_decl_803 P + aux_decl_803 Q := by
  unfold aux_decl_803
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma aux_lem_21946 (n : ℕ) (p : (𝓞 K)[X]) : aux_decl_803 (monomial n p) =
    monomial n (derivative p) := by
  unfold aux_decl_803
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma alg_hom_of_ring_hom_lem_3 (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    aux_sym_8690.d (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y P) =
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (aux_decl_803 P) +
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (derivative P) * aux_sym_8690.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [aux_sym_42, eval₂_add, map_add, aux_eq_lem_4951] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [aux_lem_21946, derivative_monomial]
    simp only [aux_sym_42, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, ring_hom_alg_hom_lem_6,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma alg_hom_ne_zero_of_ring_hom_lem (M : AuxNs400 K δ Λ) (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (y : Ω) :
    aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 aux_sym_8690.transcendental
  simpa [aux_sym_42, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem alg_hom_of_ring_hom_lem_8 (M : AuxNs400 K δ Λ) (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (y : Ω)
    (hM : M.AuxNs4317 ι aux_sym_8690 y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.R) *
        aux_sym_8690.d (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y A / aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * aux_sym_8690.d (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.R)) *
        (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y A / aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y
            (.C M.Δ) ^ (k + 1)) =
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (auxDef_3067 M e c k A) /
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y with aux_sym_398
  have hD := alg_hom_ne_zero_of_ring_hom_lem M ι aux_sym_8690 y
  rw [← aux_sym_398] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (aux_decl_803 M.g) + ev (derivative M.g) * aux_sym_8690.d y = 0 := by
    rw [aux_sym_398, ← alg_hom_of_ring_hom_lem_3, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.aux_sym_1393
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [aux_sym_398, aux_sym_42, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * aux_sym_8690.d y = - (ev M.B * ev (aux_decl_803 M.g)) := by
    linear_combination ev M.B * h0 - aux_sym_8690.d y * hB
  have hC : ∀ p : (𝓞 K)[X], aux_sym_8690.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [aux_sym_398, alg_hom_of_ring_hom_lem_3, derivative_C, aux_decl_803]
    simp [aux_sym_42, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap aux_sym_4014 Ω).comp ι).comp (algebraMap (𝓞 K) K)) aux_sym_8690.t) y P :=
    fun _ => rfl
  have h_step_11672 : aux_sym_8690.d y = -(ev M.B * ev (aux_decl_803 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have h_step_8017 : aux_sym_8690.d (ev A) = ev (aux_decl_803 A) + ev (derivative A) * aux_sym_8690.d y := alg_hom_of_ring_hom_lem_3 ι aux_sym_8690 y A
  rw [hE (auxDef_3067 M e c k A)]
  simp only [auxDef_3067, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, h_step_8017, h_step_11672]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end aux_sym_4781.AuxNs4211
