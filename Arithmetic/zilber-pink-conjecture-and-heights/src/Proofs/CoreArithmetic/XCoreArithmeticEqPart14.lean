import Proofs.CoreArithmetic.XCoreArithmeticEqPart6
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticEqPart3
import Proofs.CoreArithmetic.XCoreArithmeticEqPart13
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
section
variable {n l p : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : CoreArithmeticNs1920 n A}
end
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem core_arithmetic_eq_lem_11838 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (core_arithmetic_eq_lem_3080 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred24) : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 5)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) CoreArithmeticNs2114 := PureShimura.CoreArithmeticNs1734.X.CoreArithmeticNs1752.up ( (k.core_arithmetic_eq_lem_264 ((core_arithmetic_prop_lem_3628 matrix_linear_eq_lem_308).core_arithmetic_eq_lem_264 (core_arithmetic_prop_lem_3628 (core_arithmetic_eq_lem_19324 core_arithmetic_eq_lem_3080)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, core_arithmetic_eq_lem_3080, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.matrix_linear_eq_lem_7568 s).2.2 1 _ _ _ _ r.tensorPower.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N} {P P' Q Q' : ArtinGaloisNs1088 e}
namespace CoreArithmeticNs2114
variable (κ : CoreArithmeticNs2114 e)
include κ
section
variable {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} {f : a.R →+* MatrixLinearNs1250 1 e.W}
include ha
end
variable {a a' c : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem core_arithmetic_prop_of_coprime_lem_16 (abs_lt_lem_178 : IsCoreArithmeticEqPred1524 (rfl : IsCoreArithmeticMemPred52 = CoreArithmeticNs1752 (h_step_hyp_11836 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.ArtinGaloisNs2186 (e.ι.comp x'') Q.y E) (s : 𝔞.CoreArithmeticNs24 a a' x (x''.comp η) P Q) : 𝔞.CoreArithmeticNs24 a c x x'' P Q := by
  obtain ⟨ha, ha', matrix_linear_mem_lem_2048, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 L
  have wn := prime_eventually_lem_4 (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have artinGaloisDef_144 := matrix_linear_prop_lem_2404 F' constantCoeff (core_arithmetic_eq_lem_21494 r)
  rw [e'] at artinGaloisDef_144 W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.monoAbsDef (r := r) hc wn ((κ.matrix_linear_iff_lem_94 hc κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha' c1 complex_analytic_ne_zero_lem_18 o).2 artinGaloisDef_144)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.monoAbsDef ha' wn artinGaloisDef_144).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.matrix_det_mem_lem_8 hc κ.pS (κ.inj_eq_lem_382 r) ha' c1 complex_analytic_ne_zero_lem_18 o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (matrix_eq_lem_1006 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.matrix_eq_lem_36 r.core_arithmetic_dvd_lem_44.1
  obtain ⟨z, m, rfl⟩ := κ.artin_galois_prop_lem_1510 hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.core_arithmetic_exists_lem_932 hc pd m
  obtain rfl := κ.matrix_linear_eq_lem_12324 ha' pd (t (.id _)).1 (κ.matrix_linear_eq_lem_10246 hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.core_arithmetic_exists_lem_1284 ha T.1 hs
  refine ⟨ha, hc, matrix_linear_mem_lem_2048, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ core_arithmetic_prop_lem_556 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 o w W'⟩, z, Y₁, t₁,
    abs_lt_lem_178 L cp a ha _ _ _ (core_arithmetic_dvd_lem_44 r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.card_abs_prod_le_lem hc w pd m) ?_⟩
  convert ψ using 1
  have i := matrix_linear_eq_lem_2140 (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (matrix_eq_lem_1006 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end CoreArithmeticNs2114
end PureShimura.CoreArithmeticNs1734.X
