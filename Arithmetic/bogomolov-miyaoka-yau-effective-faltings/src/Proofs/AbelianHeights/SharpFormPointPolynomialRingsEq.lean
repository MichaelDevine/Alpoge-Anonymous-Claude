import Proofs.WittSubspace.SharpFormWittSubspacePred8

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm AbcStatement
open Fintype (card)

namespace AbelianHeightsPointNs2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ F : Type} [CommRing F] (w : σ → F) (t : F) (Q : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ Q).eval₂ (aeval w).toRingHom t = aeval (fun o => o.elim t w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem poly_deriv_eq_of_mvpoly_lem_8 {σ : Type} (Q : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none Q) = Polynomial.derivative (optionEquivLeft ℤ σ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rcases o with _ | s
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul] <;> ring
    · simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem deriv_eq_zero_of_mvpoly_poly_lem_12 {σ F : Type} [CommRing F] {w : σ → F} {t : F} {Q : MvPolynomial (Option σ) ℤ}
    (h : ∀ k, aeval w ((optionEquivLeft ℤ σ Q).coeff k) = 0) : aeval (fun o => o.elim t w) (pderiv none Q) = 0 := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_666, poly_deriv_eq_of_mvpoly_lem_8, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  have h0 : (optionEquivLeft ℤ σ Q).map (aeval w).toRingHom = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact h k
  rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero]

theorem inj_eq_lem_452 {σ ν : Type} (l : ν) :
    Function.Injective (fun o : Option σ => o.elim (Sum.inr l) Sum.inl : Option σ → σ ⊕ ν) := by
  intro o o' h
  rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all

theorem deriv_eq_zero_of_mvpoly_poly_lem_24 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) {i j : ν} (h : i ≠ j) :
    pderiv (Sum.inr j) (contradiction_of_plaquette_and_expander_routing R i) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars ?_
  intro hj
  unfold contradiction_of_plaquette_and_expander_routing at hj
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ (R i) hj)
  rcases o with _ | s
  · simp at ho; exact h ho
  · simp at ho

theorem abelian_heights_eq_lem_2424 {σ F : Type} {r : ℕ} (x : σ ⊕ Fin r → F) (l : Fin r) :
    x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
  funext o
  rcases o with _ | s <;> rfl

section Point
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
  {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F}

theorem abelian_heights_eq_zero_lem_208 (htan : Tangent2 (contradiction_of_plaquette_and_expander_routing R) x V) (l : Fin r) :
    (optionEquivLeft ℤ σ (R l)).eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr l)) = 0 := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, ← abelian_heights_eq_lem_2424, ← aeval_rename]
  exact htan.1 l

theorem coeff_exists_lem_2 (htan : Tangent2 (contradiction_of_plaquette_and_expander_routing R) x V) (l : Fin r) :
    ∃ k, aeval (x ∘ Sum.inl) ((optionEquivLeft ℤ σ (R l)).coeff k) ≠ 0 := by
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  apply htan.2.1
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  rw [Matrix.of_apply]
  by_cases hj : l = j
  · subst hj
    rw [show pderiv (Sum.inr l) (contradiction_of_plaquette_and_expander_routing R l) =
        rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
        pderiv_rename (inj_eq_lem_452 l) none (R l), aeval_rename, abelian_heights_eq_lem_2424]
    exact deriv_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_eq_lem_7230
  · rw [deriv_eq_zero_of_mvpoly_poly_lem_24 R hj, map_zero]

end Point

theorem abelian_heights_prop_of_mvpoly_poly_lem_54 (h_step_hyp_30772 : CombinatoricsGraphNs518) {σ : Type} {r g g' : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    (hg : g ≤ g') (h : ∀ l, Bounded2 g (R l)) (l : Fin r) : Bounded2 g' (contradiction_of_plaquette_and_expander_routing R l) := by
  obtain ⟨hmono, -⟩ := h_step_hyp_30772 (Option σ) (σ ⊕ Fin r) g g' (R l) 0
  obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := h_step_hyp_30772 (Option σ) (σ ⊕ Fin r) g' g' (R l) 0
  exact h_eq_hyp_9790 (hmono hg (h l)) _

theorem abelian_heights_prop_of_mvpoly_poly_lem_94 (h_step_hyp_30772 : CombinatoricsGraphNs518) {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (h : Bounded2 g P) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_norm_lt_hyp_22, -⟩ := h_step_hyp_30772 σ σ g g 0 0
  exact h_norm_lt_hyp_22 P h

theorem abelian_heights_le_lem_6 {a β E N K1 K2 d r : ℕ} (hE : 1 ≤ E) (h_exp_le_hyp_114 : E ^ 2 + 2 * E + 3 ≤ 11 ^ 161)
    (hN : N ≤ 2 ^ ((a + β + 2) * a)) (hK1 : K1 ≤ 2 ^ (((a + β + 2) * E + 1) * E))
    (hK2 : 1 + r * K2 ≤ 2 ^ (β + (a + β + 2) * E + 1)) (hd : d ≤ 2 ^ a) :
    N * K1 * (1 + r * K2) * d ≤ wittSubspaceDef_326 a β := by
  have h1 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (β + 1) * ((a + 2) * (a + E ^ 2 + E) + E + 1 + a) := by
    calc _ ≤ (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a +
          ((a * β + β) * (a + E ^ 2 + E) + β * (E + a)) := Nat.le_add_right _ _
      _ = _ := by ring
  have h_step_hyp_34306 : a + E ^ 2 + E ≤ (a + 11) * (E ^ 2 + E + 1) := by
    calc _ ≤ (a + E ^ 2 + E) + (a * E ^ 2 + a * E + 10 * E ^ 2 + 10 * E + 11) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2b : E + 1 + a ≤ (a + 11) ^ 2 * (E + 2) := by
    calc _ ≤ (E + 1 + a) + (a ^ 2 * E + 2 * a ^ 2 + 22 * a * E + 43 * a + 120 * E + 241) := Nat.le_add_right _ _
      _ = _ := by ring
  have h2 : (a + 2) * (a + E ^ 2 + E) + E + 1 + a ≤ (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) := by
    have h_step_hyp_60864 : (a + 2) * (a + E ^ 2 + E) ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) :=
      Nat.mul_le_mul (by omega) h_step_hyp_34306
    calc _ ≤ (a + 11) * ((a + 11) * (E ^ 2 + E + 1)) + (a + 11) ^ 2 * (E + 2) := by
          linarith [h_step_hyp_60864, h2b]
      _ = _ := by ring
  have h3 : (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 163 := by
    calc (a + 11) ^ 2 * (E ^ 2 + 2 * E + 3) ≤ (a + 11) ^ 2 * 11 ^ 161 := Nat.mul_le_mul_left _ h_exp_le_hyp_114
      _ ≤ (a + 11) ^ 2 * (a + 11) ^ 161 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 11) ^ 163 := by rw [← pow_add]
  have matrix_linear_eq_lem_5150 : (a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a ≤
      (a + 11) ^ 163 * (β + 1) :=
    h1.trans ((Nat.mul_le_mul_left _ (h2.trans h3)).trans (mul_comm _ _).le)
  unfold wittSubspaceDef_326
  calc N * K1 * (1 + r * K2) * d ≤ 2 ^ ((a + β + 2) * a) * 2 ^ (((a + β + 2) * E + 1) * E) *
        2 ^ (β + (a + β + 2) * E + 1) * 2 ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hK1) hK2) hd
    _ = 2 ^ ((a + β + 2) * a + ((a + β + 2) * E + 1) * E + (β + (a + β + 2) * E + 1) + a) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((a + 11) ^ 163 * (β + 1)) := Nat.pow_le_pow_right two_pos matrix_linear_eq_lem_5150

end AbelianHeightsPointNs2

open AbelianHeightsPointNs2 in
theorem abelian_heights_eq_lem_2190 : AbelianHeightsPointNs2 := by
  intro prop_fld_480 h_step_hyp_30772 h_mem_hyp_3848 hQ h_step_hyp_43010 hR F σ _ _ _ _ a β r R x V hP matrix_linear_iff_lem_906 logFinPlaceDef _ _
  obtain ⟨hda, hr, hRb, -, htan⟩ := hP
  have core_arithmetic_exists_lem_630 : CoreArithmeticNs24 0 (coreArithmeticDef_1626 0) (coreArithmeticDef_1626 0)^[9] := ⟨(prop_fld_480 0).1, fun _ => le_rfl⟩
  have h_step_hyp_9170 : ∀ b, (coreArithmeticDef_1626 0)^[9] b ≤ (b + 2) ^ (11 ^ 18) := fun b => by
    have := (prop_fld_480 0).2.1 9 b
    rwa [zero_add, zero_add, show 2 * 9 = 18 from rfl] at this
  have h_eq_hyp_4530 := hQ _ _ _ core_arithmetic_exists_lem_630
  have h_step_hyp_5246 := h_step_hyp_43010 _ _ _ core_arithmetic_exists_lem_630
  have h_step_hyp_3308 := hR _ _ _ core_arithmetic_exists_lem_630
  obtain ⟨E, val_fld_2826, h_exp_le_hyp_114, h_eq_hyp_696⟩ : ∃ E, 1 ≤ E ∧ E ^ 2 + 2 * E + 3 ≤ 11 ^ 161 ∧ ∀ b, (coreArithmeticDef_1626 0)^[9] b ≤ (b + 2) ^ E :=
    ⟨11 ^ 18, Nat.one_le_pow _ _ (by norm_num), by norm_num, h_step_hyp_9170⟩
  generalize (coreArithmeticDef_1626 0)^[9] = G at h_eq_hyp_4530 h_step_hyp_5246 h_step_hyp_3308 h_eq_hyp_696
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ F = d := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  rw [hd] at hda
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_lt_hyp_842 : (0 : ℝ) < d := by linarith
  have h_mem_hyp_4368 : (d : ℝ) ≠ 0 := h_lt_hyp_842.ne'
  have h_eq_hyp_7622 : ∀ y : F, ht y = logHeight₁ y / d := fun y => by rw [← hd]; unfold ht; rfl
  obtain ⟨S, hS⟩ : ∃ S, ∑ s, logHeight₁ (x (Sum.inl s)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  obtain ⟨T, hT⟩ : ∃ T, ∑ l, logHeight₁ (x l) = T := ⟨_, rfl⟩
  have e : ∀ (K U : ℝ), K * (1 + U / d) * d = K * (d + U) := fun K U => by
    rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ h_mem_hyp_4368]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, logHeight₁ (x (.inr j)) ≤ (G (2 ^ β) : ℝ) * d * (1 + S) := by
    intro j
    have h := h_step_hyp_3308 (2 ^ β) F σ (x ∘ Sum.inl) (x (.inr j)) (optionEquivLeft ℤ σ (R j))
      (abelian_heights_prop_of_mvpoly_poly_lem_94 h_step_hyp_30772 (hRb j)) (coeff_exists_lem_2 htan j) (abelian_heights_eq_zero_lem_208 htan j)
    simp only [h_eq_hyp_7622, Function.comp_apply] at h
    rw [← Finset.sum_div, hS, div_le_iff₀ h_lt_hyp_842, e] at h
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg h_ne_zero_hyp_1506 hS0) (sub_nonneg.2 hdR)]
  have h_le_hyp_6890 : T ≤ S + r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
    have h2 : ∑ j : Fin r, logHeight₁ (x (.inr j)) ≤ r * ((G (2 ^ β) : ℝ) * d * (1 + S)) := by
      calc _ ≤ ∑ _j : Fin r, ((G (2 ^ β) : ℝ) * d * (1 + S)) := Finset.sum_le_sum fun j _ => witt_subspace_prop_of_mvpoly_poly_lem_138 j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hT, Fintype.sum_sum_type, hS]
    linarith
  have hg : card σ + r ≤ a + 2 ^ β := by omega
  have h_eq_hyp_8644 := h_step_hyp_5246 (a + 2 ^ β) σ (Fin r) F (contradiction_of_plaquette_and_expander_routing R) x V
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact hg) (abelian_heights_prop_of_mvpoly_poly_lem_54 h_step_hyp_30772 (Nat.le_add_left _ _) hRb) htan
  have h_step_hyp_5298 : ∀ I : σ → σ ⊕ Fin r, logHeight₁ (matrixDetDef_4 x V I) ≤
      (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) := by
    intro I
    have h := h_eq_hyp_4530 (G (a + 2 ^ β)) F (σ ⊕ Fin r) x (matrixDetDef_4 x V I) (h_eq_hyp_8644.2.2 I)
    simp only [h_eq_hyp_7622] at h
    rw [← Finset.sum_div, hT, div_le_iff₀ h_lt_hyp_842, e] at h
    have hK : (0 : ℝ) ≤ G (G (a + 2 ^ β)) := Nat.cast_nonneg _
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G (2 ^ β) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hdR hS0, mul_nonneg (mul_nonneg hr0 h_ne_zero_hyp_1506) (mul_nonneg h_lt_hyp_842.le (by linarith : (0:ℝ) ≤ 1 + S))]
  have hsum : infPlaceFinPlaceDef_4 (matrixDetDef_4 x V) (fun I s => x (I s)) matrix_linear_iff_lem_906 logFinPlaceDef ≤
      (((card σ + r) ^ card σ : ℕ) : ℝ) * ((G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S))) := by
    calc _ ≤ ∑ I : σ → σ ⊕ Fin r, logHeight₁ (matrixDetDef_4 x V I) := h_mem_hyp_3848 F (σ → σ ⊕ Fin r) σ _ _ matrix_linear_iff_lem_906 logFinPlaceDef
      _ ≤ ∑ _I : σ → σ ⊕ Fin r, (G (G (a + 2 ^ β)) : ℝ) * (d * (1 + r * G (2 ^ β)) * (1 + S)) :=
          Finset.sum_le_sum fun I _ => h_step_hyp_5298 I
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]
  have hpa : a < 2 ^ a := Nat.lt_two_pow_self
  have hq : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hm : 2 ^ (a + β + 2) = 2 ^ a * 2 ^ β * 4 := by rw [pow_add, pow_add]; norm_num
  have hg2 : a + 2 ^ β + 2 ≤ 2 ^ (a + β + 2) := by rw [hm]; nlinarith
  have h_step_hyp_43500 : 1 ≤ (a + β + 2) * E := by nlinarith
  have h_le_hyp_724 : G (a + 2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
    (h_eq_hyp_696 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hg2 E)
  have h_val_le_hyp_16 : 2 ≤ 2 ^ ((a + β + 2) * E) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h_step_hyp_43500
  have hK1 : G (G (a + 2 ^ β)) ≤ 2 ^ (((a + β + 2) * E + 1) * E) := by
    refine (h_eq_hyp_696 _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ E
    rw [pow_succ]
    omega
  have hK2 : 1 + r * G (2 ^ β) ≤ 2 ^ (β + (a + β + 2) * E + 1) := by
    have h1 : G (2 ^ β) ≤ 2 ^ ((a + β + 2) * E) :=
      (h_eq_hyp_696 _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) E)
    have h2 : r * G (2 ^ β) ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.mul_le_mul hr h1
    have h3 : 1 ≤ 2 ^ β * 2 ^ ((a + β + 2) * E) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ, pow_add]
    generalize r * G (2 ^ β) = u at h2 ⊢
    generalize 2 ^ β * 2 ^ ((a + β + 2) * E) = v at h2 h3 ⊢
    omega
  have hN : (card σ + r) ^ card σ ≤ 2 ^ ((a + β + 2) * a) := by
    rw [pow_mul]
    calc (card σ + r) ^ card σ ≤ (2 ^ (a + β + 2)) ^ card σ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 ^ (a + β + 2)) ^ a := Nat.pow_le_pow_right (by positivity) (by omega)
  have h_le_hyp_7622 : d ≤ 2 ^ a := by omega
  have hC := abelian_heights_le_lem_6 val_fld_2826 h_exp_le_hyp_114 hN hK1 hK2 h_le_hyp_7622
  have zmodDef_324 : (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) ≤
      (wittSubspaceDef_326 a β : ℝ) := by exact_mod_cast hC
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
    simpa using h2)
  rw [hS]
  calc infPlaceFinPlaceDef_4 (matrixDetDef_4 x V) (fun I s => x (I s)) matrix_linear_iff_lem_906 logFinPlaceDef ≤ _ := hsum
    _ = (((card σ + r) ^ card σ * G (G (a + 2 ^ β)) * (1 + r * G (2 ^ β)) * d : ℕ) : ℝ) * (1 + S) := by
        push_cast; ring
    _ ≤ (wittSubspaceDef_326 a β : ℝ) * (1 + S) := mul_le_mul_of_nonneg_right zmodDef_324 (by linarith)
    _ ≤ Real.log |(discr F : ℝ)| + (wittSubspaceDef_326 a β : ℝ) * (1 + S) := by linarith

end Arithmetic2.V.SharpForm
