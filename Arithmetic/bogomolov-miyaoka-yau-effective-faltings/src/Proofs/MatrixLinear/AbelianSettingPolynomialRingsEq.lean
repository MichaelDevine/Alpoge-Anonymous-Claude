import Proofs.PolynomialRings.AbelianSettingMatrixLinearNs134
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesEqPart2

namespace AbelianSetting

namespace MatrixLinearNs2172

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {L : Type} [Field L] [Algebra k L] {p : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hp : p.IsHomogeneous m) (u : L) (y : Fin (r + 1) → L) : aeval (u • y) p = u ^ m * aeval y p := by
  rw [aeval_def, aeval_def]
  exact SchemesCurvesNs668.schemes_curves_eq_of_mvpoly_poly_lem_112 (algebraMap k L) hp u y

theorem MatrixLinearNs134.smul (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) {y : Fin (r + 1) → E} (hy : MatrixLinearNs134 ρ y) {u : E}
    (hu : u ≠ 0) : MatrixLinearNs134 ρ (u • y) := by
  refine ⟨smul_ne_zero hu hy.1, fun i => ?_⟩
  obtain ⟨m, hm⟩ := hρ i
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hm, hy.2 i, mul_zero]

theorem matrix_linear_prop_of_mvpoly_poly_lem_4 (hρ : Corollaries.LogCotangent.Homogeneous2 ρ) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K} {b : Fin (r + 1)}
    (hξ : ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y b = 1 → aeval y a = 0))
    {s : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hs : s.IsHomogeneous e)
    (h_step_hyp_26672 : ∀ (f : MvPolynomial (Fin (r + 1)) k) (m : ℕ), f.IsHomogeneous m →
      (∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) k,
        ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y j = 1 → aeval y f = aeval y (s * t)) :
    (RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical := by
  intro g ⟨N, hN⟩
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hN
  obtain ⟨t₀, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have ha' := (hξ a).1 (by simpa using ha)
  have h1 : ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → y b = 1 → aeval y s = 0 → aeval y g = 0 := by
    intro y hy hyb hsy
    have := congrArg (aeval y) hac
    rw [map_add, ha' y hy hyb, map_mul, hsy, mul_zero, add_zero, map_pow] at this
    exact pow_eq_zero_iff'.1 this.symm |>.1
  obtain ⟨p, hp, hpg⟩ := Corollaries.LogCotangent.mvpoly_poly_eq_lem_2184 g b g.totalDegree le_rfl
  have hf : (X b * p).IsHomogeneous (1 + g.totalDegree) := (isHomogeneous_X k b).mul hp
  have h2 : ∀ y : Fin (r + 1) → E, MatrixLinearNs134 ρ y → aeval y s = 0 → aeval y (X b * p) = 0 := by
    intro y hy hsy
    rw [map_mul, aeval_X]
    by_cases hyb : y b = 0
    · rw [hyb, zero_mul]
    · have hy' := hy.smul hρ (inv_ne_zero hyb)
      have h_eq_hyp_3392 : ((y b)⁻¹ • y) b = 1 := by simp [hyb]
      have hs' : aeval ((y b)⁻¹ • y) s = 0 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 hs, hsy, mul_zero]
      have hg' := h1 _ hy' h_eq_hyp_3392 hs'
      rw [← hpg E _ h_eq_hyp_3392, polynomial_rings_eq_of_mvpoly_poly_lem_662 hp] at hg'
      rcases mul_eq_zero.1 hg' with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 (inv_ne_zero hyb)
      · rw [h, mul_zero]
  obtain ⟨t, ht⟩ := h_step_hyp_26672 _ _ hf h2 b
  have h3 : g - s * t ∈ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := by
    rw [RingHom.mem_ker]
    refine (hξ _).2 fun y hy hyb => ?_
    have := ht y hy hyb
    rw [map_mul, aeval_X, hyb, one_mul, hpg E _ hyb] at this
    rw [map_sub, this, sub_self]
  have : g = (g - s * t) + t * s := by ring
  rw [this]
  exact Submodule.add_mem_sup h3 (Ideal.mem_span_singleton'.2 ⟨t, rfl⟩)

end MatrixLinearNs2172

end AbelianSetting
