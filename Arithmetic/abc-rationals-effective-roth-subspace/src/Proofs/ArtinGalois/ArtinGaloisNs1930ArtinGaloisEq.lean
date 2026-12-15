import Proofs.ArtinGalois.ArtinGaloisNs1930Deriv80

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

omit [NumberField K] in
private lemma artin_galois_eq_zero_lem_960 (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (a : 𝓞 K) :
    ConvexMeasureNs1758.d ((((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact ConvexMeasureNs1758.d.map_algebraMap _

omit [NumberField K] in
private lemma deriv_eq_lem_794 (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (p : (𝓞 K)[X]) :
    ConvexMeasureNs1758.d (eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ConvexMeasureNs1758.t p) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ConvexMeasureNs1758.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, ConvexMeasureNs1758.prop_fld_1214,
      artin_galois_eq_zero_lem_960, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma deriv_eq_lem_310 (P Q : (𝓞 K)[X][X]) : derivDef_80 (P + Q) = derivDef_80 P + derivDef_80 Q := by
  unfold derivDef_80
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma deriv_eq_lem_592 (n : ℕ) (p : (𝓞 K)[X]) : derivDef_80 (monomial n p) =
    monomial n (derivative p) := by
  unfold derivDef_80
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma deriv_eq_lem_222 (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (y : Ω) (P : (𝓞 K)[X][X]) :
    ConvexMeasureNs1758.d (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y P) =
        value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (derivDef_80 P) +
      value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (derivative P) * ConvexMeasureNs1758.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [value_2, eval₂_add, map_add, deriv_eq_lem_310] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [deriv_eq_lem_592, derivative_monomial]
    simp only [value_2, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_lem_794,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma artin_galois_ne_zero_lem_172 (M : ArtinGaloisNs80 K δ Λ) (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (y : Ω) :
    value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 ConvexMeasureNs1758.transcendental
  simpa [value_2, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem artin_galois_prop_lem_2932 (M : ArtinGaloisNs80 K δ Λ) (ι : K →+* AlgebraicNumbers) (ConvexMeasureNs1758 : CoreArithmeticNs2430 Ω) (y : Ω)
    (hM : M.ArtinGaloisNs1996 ι ConvexMeasureNs1758 y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.R) *
        ConvexMeasureNs1758.d (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y A / value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * ConvexMeasureNs1758.d (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.R)) *
        (value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y A / value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y
            (.C M.Δ) ^ (k + 1)) =
      value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (derivDef_42 M e c k A) /
        value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := value_2 ((algebraMap AlgebraicNumbers Ω).comp ι) ConvexMeasureNs1758.t y with matrix_linear_eq_of_mvpoly_poly_lem_12
  have hD := artin_galois_ne_zero_lem_172 M ι ConvexMeasureNs1758 y
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (derivDef_80 M.g) + ev (derivative M.g) * ConvexMeasureNs1758.d y = 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, ← deriv_eq_lem_222, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.artin_galois_eq_lem_1140
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, value_2, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * ConvexMeasureNs1758.d y = - (ev M.B * ev (derivDef_80 M.g)) := by
    linear_combination ev M.B * h0 - ConvexMeasureNs1758.d y * hB
  have hC : ∀ p : (𝓞 K)[X], ConvexMeasureNs1758.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, deriv_eq_lem_222, derivative_C, derivDef_80]
    simp [value_2, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap AlgebraicNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) ConvexMeasureNs1758.t) y P :=
    fun _ => rfl
  have h_mem_hyp_934 : ConvexMeasureNs1758.d y = -(ev M.B * ev (derivDef_80 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have h_sum_le_hyp_20 : ConvexMeasureNs1758.d (ev A) = ev (derivDef_80 A) + ev (derivative A) * ConvexMeasureNs1758.d y := deriv_eq_lem_222 ι ConvexMeasureNs1758 y A
  rw [hE (derivDef_42 M e c k A)]
  simp only [derivDef_42, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, h_sum_le_hyp_20, h_mem_hyp_934]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ExplicitBounds.ArtinGaloisNs1930
