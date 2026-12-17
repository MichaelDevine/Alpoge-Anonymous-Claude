module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs5639

theorem aux_eq_lem_6701 {F : Type} [Field F] [CharZero F] (g : aux_sym_3199) (z : ℚ × ℚ) :
    aevalAeval (z.1 : F) (z.2 : F) g = (ev g z : F) := by
  have h : aevalAeval (R := ℚ) (z.1 : F) (z.2 : F) =
      (Algebra.ofId ℚ F).comp (aevalAeval (R := ℚ) z.1 z.2) := by
    apply (aevalAevalEquiv ℚ F).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval, Algebra.ofId_apply, eq_ratCast]
  rfl

theorem aux_lem_32002 (c : ℚ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (γ : F), γ ^ 3 = (c : F) := by
  let F := (X ^ 3 - C c : ℚ[X]).SplittingField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have aux_sym_8921 : (X ^ 3 - C c : ℚ[X]).degree = 3 := by
    rw [degree_X_pow_sub_C (by norm_num)]; rfl
  have aux_sym_2720 := SplittingField.splits (X ^ 3 - C c : ℚ[X])
  obtain ⟨γ, hγ⟩ := aux_sym_2720.exists_eval_eq_zero (by rw [degree_map, aux_sym_8921]; norm_num)
  refine ⟨F, inferInstance, ⟨⟩, γ, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hγ
  rw [hγ, eq_ratCast]

theorem aux_eq_lem_13281 {A : Type} [Field A] [CharZero A] (x y : A) (f : aux_sym_3199) (a : ℚ) :
    aevalAeval x y (f - C (C a)) = aevalAeval x y f - a := by
  rw [map_sub, aevalAeval_C, aeval_C, eq_ratCast]

end AuxNs5639

open AuxNs5639 in
theorem aux_sym_3687 : AuxNs5639 := by
  intro hL hT hC hI f a b hm hd hab hga hgb
  obtain ⟨hsa, A₁, A₂, hA₁, hA₂, Ω, _, _, x, ρ, hfx, aux_sym_6778⟩ := hga
  obtain ⟨aux_sym_8090, B, B', hB, -, Ω', _, _, x', ρ', -, h_step_2570⟩ := hgb
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact h_step_2570 (by rw [map_zero, div_zero]; exact isAlgebraic_zero)
  have hG : ∀ e : ℚ, f - C (C e) ≠ 0 := by
    intro e h
    rw [sub_eq_zero] at h
    rw [h, natDegree_C] at hd
    omega
  have h_step_6161 : aevalAeval x ρ (f - C (C b)) ≠ 0 := by
    rw [aux_eq_lem_13281, hfx, sub_ne_zero]
    exact_mod_cast hab
  obtain ⟨K, _, _, P, s, htop, hfin, hs, huniv⟩ := hC f a b hm hd hab hsa
  have hind := hI K Ω P x ρ (B * (f - C (C a))) (A₂ * (f - C (C b))) (A₁ * (f - C (C b)))
    (mul_ne_zero hB0 (hG a)) (by rw [map_mul, aux_eq_lem_13281, hfx, sub_self, mul_zero])
    (by rwa [map_mul, map_mul, mul_div_mul_right _ _ h_step_6161])
  have hU := hind.ne_zero 0
  have hW : P.aux_sym_262 (A₁ * (f - C (C b))) ≠ 0 := fun h => hU (by simp [h])
  simp only [Matrix.cons_val_zero] at hU
  simp only [AuxNs1909.aux_sym_262, map_mul, aux_eq_lem_13281] at hU hW hind
  have hBK := left_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have haK := right_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have hAK := left_ne_zero_of_mul hW
  have h_step_44602 := right_ne_zero_of_mul hW
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply haK
    rw [AuxNs1909.aux_sym_262] at hs
    rw [← hs]
    ring
  have hs' : s⁻¹ ^ 3 * (P.aux_sym_262 f - a) = P.aux_sym_262 f - b := by
    rw [← hs]
    field_simp
  let φ : Fin 3 → K := ![P.aux_sym_262 (A₁ * A₁ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b)),
    P.aux_sym_262 (B * B * A₁) / ((P.aux_sym_262 f - b) ^ 2 * (P.aux_sym_262 f - a)),
    P.aux_sym_262 (A₁ * A₂ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b))]
  have h_step_28292 : ![φ 1 / φ 0, φ 2 / φ 0] = ![aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
      (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)), aevalAeval P.x P.y A₂ *
      (aevalAeval P.x P.y f - b) / (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b))] := by
    have h1 : φ 1 / φ 0 = aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.aux_sym_262 (B * B * A₁) / ((P.aux_sym_262 f - b) ^ 2 * (P.aux_sym_262 f - a)) /
        (P.aux_sym_262 (A₁ * A₁ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b))) = _
      simp only [AuxNs1909.aux_sym_262, map_mul]
      field_simp
    have h2 : φ 2 / φ 0 = aevalAeval P.x P.y A₂ * (aevalAeval P.x P.y f - b) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.aux_sym_262 (A₁ * A₂ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b)) /
        (P.aux_sym_262 (A₁ * A₁ * B) / ((P.aux_sym_262 f - a) ^ 2 * (P.aux_sym_262 f - b))) = _
      simp only [AuxNs1909.aux_sym_262, map_mul]
      field_simp
    ext i
    fin_cases i
    exacts [h1, h2]
  have hreg : ∀ i O, aux_sym_6159 O → P.AuxNs2595 O 3 (φ i) := by
    intro i O hO
    fin_cases i
    · exact hT K P s f A₁ A₁ B a b hfin hm hab hs hsa aux_sym_8090 hA₁ hA₁ hB O hO
    · exact hT K P s⁻¹ f B B A₁ b a hfin hm hab.symm hs' aux_sym_8090 hsa hB hB hA₁ O hO
    · exact hT K P s f A₁ A₂ B a b hfin hm hab hs hsa aux_sym_8090 hA₁ hA₂ hB O hO
  obtain ⟨H, h_step_8519, hfinite⟩ := hL K P s 3 φ htop (h_step_28292 ▸ hind) hreg
  refine ⟨H, h_step_8519, fun c hc => ?_⟩
  classical
  obtain ⟨F, _, _, γ, hγ⟩ := aux_lem_32002 c
  let t : ℚ × ℚ → ℚ := fun z =>
    if h : ∃ t : ℚ, c * t ^ 3 * (ev f z - b) = ev f z - a then h.choose else 0
  let g : ℚ × ℚ → Fin 3 → F := fun z => ![(z.1 : F), (z.2 : F), γ * (t z : F)]
  have hinj : Function.Injective g := by
    intro z w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_inj] at h0 h1
    exact Prod.ext h0 h1
  refine Set.Finite.of_finite_image ((hfinite F).subset ?_) hinj.injOn
  rintro _ ⟨z, ⟨h_step_21811, ht⟩, rfl⟩
  have hg0 : aevalAeval (R := ℚ) (g z 0) (g z 1) = aevalAeval (z.1 : F) (z.2 : F) := rfl
  refine ⟨fun R hR => huniv F (g z) ?_ R hR, ?_⟩
  · have h_step_16013 : c * t z ^ 3 * (ev f z - b) = ev f z - a := by
      simp only [t]
      split_ifs
      exact ht.choose_spec
    have h2 : g z 2 = γ * (t z : F) := rfl
    rw [hg0, h2, aux_eq_lem_6701, mul_pow, hγ]
    exact_mod_cast h_step_16013
  · rw [hg0, aux_eq_lem_6701]
    exact_mod_cast h_step_21811

end aux_sym_5167.AuxNs288.AuxNs2543
