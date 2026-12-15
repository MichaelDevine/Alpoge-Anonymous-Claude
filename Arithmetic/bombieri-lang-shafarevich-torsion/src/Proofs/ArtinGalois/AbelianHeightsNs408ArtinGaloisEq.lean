import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.EffectiveFormDerivExistsPred14

set_option autoImplicit false
namespace UniformPoints2.AbelianHeightsNs408
open Filter SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.MatrixLinearNs1582

theorem artin_galois_eq_lem_88 {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    PolynomialRingsNs2010 E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ PolynomialRingsNs2010 E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have ideal_zmod_eventually_lem : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), matrix_linear_eq_lem_128 (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ matrix_linear_eq_lem_128 u v ≠ 0 := fun u v => by rw [IsDerivExistsPred14, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [IsDerivExistsPred14, ← map_pow, ← map_div₀, ← abs_lt_lem_418, map_one]
  constructor
  · rintro ⟨a1, a2, a3, polynomial_rings_le_lem_1128, h1, h2, h3, v', h4, h5⟩
    choose v core_arithmetic_eq_lem_15176 using fun j a i => polynomial_rings_exists_lem_550 φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (core_arithmetic_eq_lem_15176 j a)
    exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128, (deriv_eq_of_has_deriv_lem φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(ideal_zmod_eventually_lem _ _).1 (h4 j).1, fun i => (matrix_linear_exists_of_poly_lem φ).1 ((h4 j).2 i)⟩,
      (polynomial_rings_iff_lem_290 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, polynomial_rings_le_lem_1128, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128, (deriv_eq_of_has_deriv_lem φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(ideal_zmod_eventually_lem _ _).2 (h4 j).1, fun i => (matrix_linear_exists_of_poly_lem φ).2 ((h4 j).2 i)⟩,
      (polynomial_rings_iff_lem_290 φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem artin_galois_eq_lem_1482 (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) : UniformPoints2.IsPolynomialRingsEventuallyPred26 := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := polynomial_rings_exists_lem_386 φ (y := pre e n) q
    choose τ hτ using fun i => polynomial_rings_exists_lem_386 φ (y := pre e n) (h i).1
    choose u hu using fun j i => polynomial_rings_exists_lem_386 φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((artin_galois_eq_lem_88 φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), PolynomialRingsNs2010 (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, IsArtinGaloisExistsPred460 n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (mvpoly_poly_ne_zero_lem_320 φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (artin_galois_eq_lem_88 φ τ u f).2 l, witt_subspace_eq_lem_336, fun i => ⟨core_arithmetic_exists_lem_182 i, matrix_linear_ne_zero_lem_334 i⟩⟩

end UniformPoints2.AbelianHeightsNs408
