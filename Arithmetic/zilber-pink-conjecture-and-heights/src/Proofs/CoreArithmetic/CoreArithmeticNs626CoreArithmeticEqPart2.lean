import Proofs.PolynomialRings.CoreArithmeticNs626PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.PolynomialRings.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3984IdealEq218
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N d k : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e}
  {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
section
variable {a a' : CoreArithmeticNs3552 e L} {ξ val_fld_48 Γ}
variable (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) {φ : a.R →+* a.R} (l : CoreArithmeticNs3762.Lift a φ) {x : a.R →+* e.W}
include coeff_nat_deg_sum_iff_lem l
end
variable {a a' : CoreArithmeticNs3552 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : ArtinGaloisNs3002 D D p e.δ ∧ IsDisjointExistsPred12 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : CoreArithmeticNs3762.Lift a φ)
  (f : CoreArithmeticNs3762.CoreArithmeticNs3732 (e.Φ a φ))
include h3 hδ m l f
variable (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (m' : a' ∈ e.𝒜 3)
include core_arithmetic_le_lem_4224 m'
omit h3 hδ m l f core_arithmetic_le_lem_4224 m' in
theorem core_arithmetic_eq_lem_3036 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsExistsPred264) (abs_lt_lem_142 : IsPolynomialRingsExistsPred92) (polynomial_rings_le_lem_176 : IsPolynomialRingsExistsPred116) : IsPolynomialRingsExistsPred416 := fun D 𝒞 g s => by
  obtain ⟨c1, _, IsMvpolyPolyCoeffNeZeroPred⟩ := IsMvpolyPolyCoeffNeZeroPred D 𝒞 g s
  obtain ⟨c2, -, abs_lt_lem_142⟩ := abs_lt_lem_142 D 𝒞 g s
  obtain ⟨matrix_linear_eq_lem_12938, -, polynomial_rings_le_lem_176⟩ := polynomial_rings_le_lem_176 D 𝒞 g s
  obtain ⟨combinatoricsGraphDef_634, -, K⟩ := core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 (CoreArithmeticNs3984.ideal_eq_lem_218 ty nat artinGaloisDef_1108)) D 𝒞 g s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, fun p _ e u l N α tac_step_4 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : CoreArithmeticNs170 D p 1 := ⟨1, c, complex_analytic_ne_zero_lem_18⟩
  replace K : CoreArithmeticNs3984.WittSubspaceNs754 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, measurableDef_2, -⟩, IsMvpolyPolyCoeffNeZeroPred⟩ := IsMvpolyPolyCoeffNeZeroPred p e u (by omega)
  replace abs_lt_lem_142 := abs_lt_lem_142 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_step_hyp_28310, -⟩ := id tac_step_4
  replace polynomial_rings_le_lem_176 := polynomial_rings_le_lem_176 p e u (by omega) N α D.y₀ 1 1 α tac_step_4 one one (by simp) hα 1 c
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s e.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨-, P, -, h_step_hyp_31444, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.val_fld_2590.cover 1 (mvpoly_poly_eq_lem_4 1 D.y₀) c (by rw [matrix_linear_ne_zero_lem_240]; exact matrix_linear_eq_lem_3546 o₁)
  obtain ⟨φ₀, l₀⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.val_fld_2590.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.val_fld_2590.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c complex_analytic_ne_zero_lem_18 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.val_fld_2590.cover 1 (mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 1 D.y₀)) c (by rw [matrix_linear_ne_zero_lem_240]; exact matrix_linear_eq_lem_3546 h_step_hyp_28310)
  obtain ⟨φ₁, l₁⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := polynomial_rings_le_lem_176 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, val_fld_48, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.val_fld_2590.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← det_eq_lem_132, RingHom.comp_apply, ← det_abs_le_lem_6]
    exact ((abs_lt_lem_142 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, IsSchemesCurvesNeZeroPred10, rfl, rfl, t⟩ := polynomial_rings_le_lem_176 a m a' m' ξ val_fld_48 E E' o o'
  obtain ⟨mvpolyPolyIdealDef_138, h_eq_hyp_7650, cm, -, off, -⟩ := abs_lt_lem_142 a m a' m' N _ U x x' Γ fa
  have mvpoly_poly_mem_lem_158 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp IsSchemesCurvesNeZeroPred10
  obtain ⟨_, _, v, t'⟩ := off _ mvpoly_poly_mem_lem_158
  obtain ⟨w, ε, k, h_eq_hyp_8616, h_eq_hyp_6226, -, h_step_hyp_36126⟩ := IsMvpolyPolyCoeffNeZeroPred 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => inj_eq_lem_368 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := combinatorics_graph_eq_of_matrix_sum_lem coeff_nat_deg_sum_iff_lem l K m f fun G b => schemes_curves_exists_lem_158 h_eq_hyp_8616.1 h_eq_hyp_6226 (schemes_curves_eq_lem_3642 _) (h_step_hyp_36126 G b)
  obtain ⟨h', b'⟩ := combinatorics_graph_eq_of_matrix_sum_lem coeff_nat_deg_sum_iff_lem l' K m' f' (x := z.comp x') fun G b' => linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 h_eq_hyp_7650 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (val_mem_lem_76 q t1 t).ne_zero (((torusFourierDef e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_step_hyp_31444 b b') ▸ matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (IsCoreArithmeticEqPred1214 h_eq_hyp_7650 z) _) (IsCoreArithmeticEqPred1214 (IsMatrixLinearLePred.1 f) _))
  exact ⟨sum_eq_lem_26 core_arithmetic_le_lem_4224 t t' v, coreArithmeticDef_14 K.hp.2 measurableDef_2.del m l f core_arithmetic_le_lem_4224 m' (core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 ev) t fun r k => by
    have := artin_galois_eq_lem_8756 (e.ι.comp z) U.j x x' Γ r
    rw [mvpoly_poly_mem_lem_158] at this
    rw [← this, witt_subspace_eq_zero_lem_8 U.pad fun i => mvpolyPolyIdealDef_138 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    coreArithmeticDef_2204 K.hp.2 measurableDef_2.del m l f core_arithmetic_le_lem_4224 m' coeff_nat_deg_sum_iff_lem l' f' t h h' (cm _ _ z _ _ P h_step_hyp_31444 b b')⟩
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
