module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArtinGaloisNs2582

theorem artin_galois_eq_lem_4164 {F : Type} [Field F] [CharZero F] (g : BinaryPolynomial) (z : ℚ × ℚ) :
    aevalAeval (z.1 : F) (z.2 : F) g = (ev g z : F) := by
  have h : aevalAeval (R := ℚ) (z.1 : F) (z.2 : F) =
      (Algebra.ofId ℚ F).comp (aevalAeval (R := ℚ) z.1 z.2) := by
    apply (aevalAevalEquiv ℚ F).symm.injective
    simp
  rw [h, AlgHom.comp_apply, coe_aevalAeval_eq_evalEval, Algebra.ofId_apply, eq_ratCast]
  rfl

theorem ArtinGaloisStruct638 (c : ℚ) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (γ : F), γ ^ 3 = (c : F) := by
  let F := (X ^ 3 - C c : ℚ[X]).SplittingField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have IsPolyCoeffNatDegLePred6 : (X ^ 3 - C c : ℚ[X]).degree = 3 := by
    rw [degree_X_pow_sub_C (by norm_num)]; rfl
  have mvpoly_poly_submodule_exists_lem_6 := SplittingField.splits (X ^ 3 - C c : ℚ[X])
  obtain ⟨γ, hγ⟩ := mvpoly_poly_submodule_exists_lem_6.exists_eval_eq_zero (by rw [degree_map, IsPolyCoeffNatDegLePred6]; norm_num)
  refine ⟨F, inferInstance, ⟨⟩, γ, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow, eval_X,
    eval_C, sub_eq_zero] at hγ
  rw [hγ, eq_ratCast]

theorem artin_galois_eq_lem_8446 {A : Type} [Field A] [CharZero A] (x y : A) (f : BinaryPolynomial) (a : ℚ) :
    aevalAeval x y (f - C (C a)) = aevalAeval x y f - a := by
  rw [map_sub, aevalAeval_C, aeval_C, eq_ratCast]

end ArtinGaloisNs2582

open ArtinGaloisNs2582 in
theorem matrix_linear_eq_lem_4504 : ArtinGaloisNs2582 := by
  intro hL hT hC hI f a b hm hd hab hga hgb
  obtain ⟨hsa, A₁, A₂, hA₁, hA₂, Ω, _, _, x, ρ, hfx, matrix_linear_mem_lem_1702⟩ := hga
  obtain ⟨finrank_le_lem_260, B, B', hB, -, Ω', _, _, x', ρ', -, h_step_hyp_2966⟩ := hgb
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact h_step_hyp_2966 (by rw [map_zero, div_zero]; exact isAlgebraic_zero)
  have hG : ∀ e : ℚ, f - C (C e) ≠ 0 := by
    intro e h
    rw [sub_eq_zero] at h
    rw [h, natDegree_C] at hd
    omega
  have h_step_hyp_7034 : aevalAeval x ρ (f - C (C b)) ≠ 0 := by
    rw [artin_galois_eq_lem_8446, hfx, sub_ne_zero]
    exact_mod_cast hab
  obtain ⟨K, _, _, P, s, htop, hfin, hs, huniv⟩ := hC f a b hm hd hab hsa
  have hind := hI K Ω P x ρ (B * (f - C (C a))) (A₂ * (f - C (C b))) (A₁ * (f - C (C b)))
    (mul_ne_zero hB0 (hG a)) (by rw [map_mul, artin_galois_eq_lem_8446, hfx, sub_self, mul_zero])
    (by rwa [map_mul, map_mul, mul_div_mul_right _ _ h_step_hyp_7034])
  have hU := hind.ne_zero 0
  have hW : P.polynomial_rings_eq_lem_74 (A₁ * (f - C (C b))) ≠ 0 := fun h => hU (by simp [h])
  simp only [Matrix.cons_val_zero] at hU
  simp only [Plane.polynomial_rings_eq_lem_74, map_mul, artin_galois_eq_lem_8446] at hU hW hind
  have hBK := left_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have haK := right_ne_zero_of_mul (div_ne_zero_iff.mp hU).1
  have hAK := left_ne_zero_of_mul hW
  have h_step_hyp_50392 := right_ne_zero_of_mul hW
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply haK
    rw [Plane.polynomial_rings_eq_lem_74] at hs
    rw [← hs]
    ring
  have hs' : s⁻¹ ^ 3 * (P.polynomial_rings_eq_lem_74 f - a) = P.polynomial_rings_eq_lem_74 f - b := by
    rw [← hs]
    field_simp
  let φ : Fin 3 → K := ![P.polynomial_rings_eq_lem_74 (A₁ * A₁ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b)),
    P.polynomial_rings_eq_lem_74 (B * B * A₁) / ((P.polynomial_rings_eq_lem_74 f - b) ^ 2 * (P.polynomial_rings_eq_lem_74 f - a)),
    P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b))]
  have h_eq_hyp_4880 : ![φ 1 / φ 0, φ 2 / φ 0] = ![aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
      (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)), aevalAeval P.x P.y A₂ *
      (aevalAeval P.x P.y f - b) / (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b))] := by
    have h1 : φ 1 / φ 0 = aevalAeval P.x P.y B * (aevalAeval P.x P.y f - a) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.polynomial_rings_eq_lem_74 (B * B * A₁) / ((P.polynomial_rings_eq_lem_74 f - b) ^ 2 * (P.polynomial_rings_eq_lem_74 f - a)) /
        (P.polynomial_rings_eq_lem_74 (A₁ * A₁ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b))) = _
      simp only [Plane.polynomial_rings_eq_lem_74, map_mul]
      field_simp
    have h2 : φ 2 / φ 0 = aevalAeval P.x P.y A₂ * (aevalAeval P.x P.y f - b) /
        (aevalAeval P.x P.y A₁ * (aevalAeval P.x P.y f - b)) := by
      change P.polynomial_rings_eq_lem_74 (A₁ * A₂ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b)) /
        (P.polynomial_rings_eq_lem_74 (A₁ * A₁ * B) / ((P.polynomial_rings_eq_lem_74 f - a) ^ 2 * (P.polynomial_rings_eq_lem_74 f - b))) = _
      simp only [Plane.polynomial_rings_eq_lem_74, map_mul]
      field_simp
    ext i
    fin_cases i
    exacts [h1, h2]
  have hreg : ∀ i O, DivisorialModels O → P.ArtinGaloisRegularNs O 3 (φ i) := by
    intro i O hO
    fin_cases i
    · exact hT K P s f A₁ A₁ B a b hfin hm hab hs hsa finrank_le_lem_260 hA₁ hA₁ hB O hO
    · exact hT K P s⁻¹ f B B A₁ b a hfin hm hab.symm hs' finrank_le_lem_260 hsa hB hB hA₁ O hO
    · exact hT K P s f A₁ A₂ B a b hfin hm hab hs hsa finrank_le_lem_260 hA₁ hA₂ hB O hO
  obtain ⟨H, h_ne_zero_hyp_280, hfinite⟩ := hL K P s 3 φ htop (h_eq_hyp_4880 ▸ hind) hreg
  refine ⟨H, h_ne_zero_hyp_280, fun c hc => ?_⟩
  classical
  obtain ⟨F, _, _, γ, hγ⟩ := ArtinGaloisStruct638 c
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
  rintro _ ⟨z, ⟨h_step_hyp_24646, ht⟩, rfl⟩
  have hg0 : aevalAeval (R := ℚ) (g z 0) (g z 1) = aevalAeval (z.1 : F) (z.2 : F) := rfl
  refine ⟨fun R hR => huniv F (g z) ?_ R hR, ?_⟩
  · have h_step_hyp_18114 : c * t z ^ 3 * (ev f z - b) = ev f z - a := by
      simp only [t]
      split_ifs
      exact ht.choose_spec
    have h2 : g z 2 = γ * (t z : F) := rfl
    rw [hg0, h2, artin_galois_eq_lem_4164, mul_pow, hγ]
    exact_mod_cast h_step_hyp_18114
  · rw [hg0, artin_galois_eq_lem_4164]
    exact_mod_cast h_step_hyp_24646

end Arithmetic2.Deduction.RationalValues
