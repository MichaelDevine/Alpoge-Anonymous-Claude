import Proofs.MvPolynomial.MvpolyPolyLaurentIff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {u : AuxNs1909 k d}

theorem eval_eq_of_poly_matrix_lem (hF : polyLaurentSubalgebraDef_2) (hD : AuxNs782) (hA : AuxNs923 A γ) (hk : 0 < k) (hu : AuxNs3650 φ f u)
    {b e : Fin k → A} (hb : AuxNs146 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (he : ∀ a, e a = ∑ a', aeval φ (M a a') * b a') {c c' : ℂ} {χ D : ℂ[X]} (hχ : χ.Monic) (hD' : D.Monic)
    (hM : M.det = C c' * χ) (hg : ∀ T, (aux_sym_8060 φ T).ncard = k → aux_decl_156 φ e T = c * D.eval T) {T : ℂ}
    (hT : (u.F T).Separable) : c' ^ 2 * aux_decl_156 φ b T = c * (aux_decl_332 u.2).eval T := by
  obtain ⟨b₀, x, H⟩ := complex_lem_196 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨-, h_step_6588, hbasis, -⟩ := hD A γ k φ f hA hk hu.1 hu.2.1
  obtain ⟨c'', -, aux_sym_1661⟩ := hbasis _ b hu.2.2.2 hb
  have h₁ : C (c' ^ 2 * c'') * (χ ^ 2 * aux_decl_332 u.2) = C c * D :=
    eq_of_infinite_eval_eq _ _ <| infinite_of_finite_compl <| H.cofinite.mono fun T hT => by
      have h := h_step_6588 b e M T he
      rw [hg T (H.aux_eq_lem_9644 hT), aux_sym_1661 T (H.aux_eq_lem_9644 hT), hM] at h
      simp only [eval_mul, eval_C, eval_pow] at h ⊢
      linear_combination -h
  have h₂ : c' ^ 2 * c'' = c := by
    have h := congrArg leadingCoeff h₁
    rwa [leadingCoeff_mul_monic ((hχ.pow 2).mul (poly_of_complex_lem_3 _)), leadingCoeff_mul_monic hD', leadingCoeff_C,
      leadingCoeff_C] at h
  rw [aux_sym_1661 T (H.aux_eq_lem_9644 hT), ← mul_assoc, h₂]

theorem det_eval_ne_zero_of_poly_lem (hF : polyLaurentSubalgebraDef_2) (hA : AuxNs923 A γ) (hk : 0 < k) (hu : AuxNs3650 φ f u) {b : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a : Fin k, f ^ (a : ℕ) = ∑ a', aeval φ (N a a') * b a') {T : ℂ}
    (hT : (u.F T).Separable) : N.det.eval T ≠ 0 := by
  obtain ⟨b₀, x, H⟩ := complex_lem_196 hF hA hk hu.1 hu.2.1 hu.2.2.1
  obtain ⟨w, hw, hr⟩ := alg_hom_complex_eq_lem_9 hk (H.aux_eq_lem_9644 hT)
  have hm : ∀ i, w i ∈ aux_sym_8060 φ T := fun i => hr ▸ mem_range_self i
  have hd : (Matrix.vandermonde fun i => w i f).det = _ :=
    Eq.trans (congrArg Matrix.det (Matrix.ext fun i a => (map_pow (w i) f a).symm)) (matrix_det_eq_of_poly_lem hm hN)
  exact left_ne_zero_of_mul <| hd ▸ Matrix.det_vandermonde_ne_zero_iff.2
    fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij)

end aux_sym_5167.aux_sym_7962.AuxNs5282
