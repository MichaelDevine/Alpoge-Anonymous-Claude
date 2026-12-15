import Proofs.SchemesCurves.TInjEq154
import Proofs.CoreArithmetic.CoreArithmeticNs3984MatrixEq252
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.T
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs3984 K A MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs PolynomialRingsNs232 matrixMatrixDef_106)

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M M' B : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q Q' : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {F F' : ArtinGaloisNs1316 e}
  {a a' k k' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {α : CoreArithmeticNs1920 D.n ℚ} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : CoreArithmeticNs1920 e.s.N ℂ}
  {j Y : CoreArithmeticNs1920 e.s.N e.w.V} {Z : IsPolynomialRingsEqPred490 e.s.N e.w.V} {z : IsPolynomialRingsEqPred490 e.s.N ℂ}
theorem core_arithmetic_eq_of_coprime_lem {i : ℕ} (u : ArtinGaloisNs3002 D D (d * p ^ i) α) (cd : d.Coprime p) (m : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3) : ArtinGaloisNs3002 D D (p ^ i) α := by
  have k : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∃ A, matrixMatrixDef_106 A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) → ∃ A, matrixMatrixDef_106 A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => artin_galois_iff_lem_806.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact norm_lt_lem_68 (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := complex_analytic_iff_lem_66.1 u
  exact complex_analytic_iff_lem_66.2 ⟨pow_pos combinatorics_graph_prop_lem_2.pos i, h1, h2, h3, k α h4 fun _ => core_arithmetic_mem_lem_518 m, k _ h5 fun q => norm_lt_lem_98 (p := p) u ▸ core_arithmetic_iff_lem_468.1 m.2.2 q⟩
theorem core_arithmetic_mem_lem_1298 (l : 3 ∣ M) (m : a ∈ matrix_linear_exists_lem_1216 D p M) : a ∈ matrix_linear_exists_lem_1216 D p 3 := ⟨m.1, matrix_linear_eq_lem_3248 l m.2.1, m.2.2⟩
theorem core_arithmetic_eq_lem_21138 {v : PolynomialRingsNs1684.ArtinGaloisNs2550 p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : PolynomialRingsNs232 C v M n f) (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : y ∈ D.X) (i) :
    f (arithmeticAction γ y) / C.θ 3 (arithmeticAction γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (core_arithmetic_eq_lem_4192 γ y ▸ (matrix_linear_mem_lem_924 g).2.1.2 y m)).2 ⟨γ, core_arithmetic_le_lem_6248 l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem matrix_linear_iff_lem_722 (u : a ∈ matrix_linear_exists_lem_1216 D p M) (u' : a' ∈ matrix_linear_exists_lem_1216 D p M) (m : k ∈ matrix_linear_exists_lem_1216 D p 3) (m' : k' ∈ matrix_linear_exists_lem_1216 D p 3) {b} (i : b ∈ matrix_linear_exists_lem_1216 D p 3)
    (t : IsNormLePred52 M (b * (a * k)) (a' * k')) : IsNormLePred52 M b (k' * k⁻¹) := by
  have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 m.2.2) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_518 i) (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 m) u.2.1)))
    (core_arithmetic_dvd_lem_168 t (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, core_arithmetic_mem_lem_406 h3 m.1, mul_one] at this
theorem core_arithmetic_iff_lem_1044 (L : ConvexMeasureSitesNs p M) (r : CoreArithmeticNs3162 M k P y F) : CoreArithmeticNs3162 M k P y' F' ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y ∧ F' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), matrix_linear_le_lem_2088⟩ := schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 w) w'
    have i := matrix_linear_mem_lem_1602 h3 (matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 L.2.1 u) m) (t2 ▸ matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := artin_galois_le_lem_2804 hk cd L.1 L.2.2 ⟨i.1, core_arithmetic_mem_lem_406 h3 m.1 ▸ matrix_linear_iff_lem_722 h3 u u' m m i (t2 ▸ artin_galois_eq_lem_6518), i.2.2⟩
    exact ⟨γ, g, t1.trans (core_arithmetic_eq_lem_4192 _ _), matrix_linear_le_lem_2088⟩
  · have i := core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 (core_arithmetic_le_lem_6248 L.2.1 g))
    exact ⟨m, _, matrix_mem_lem_130 ⟨i.1, matrix_eq_of_prime_lem_30 g combinatorics_graph_prop_lem_2, i.2.2⟩ u, schemes_curves_eq_lem_24 w (schemes_curves_prop_lem_1308 (core_arithmetic_le_lem_6248 L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem core_arithmetic_exists_of_coprime_lem_2 (L : ConvexMeasureSitesNs p M) (r : CoreArithmeticNs3162 M k P y F) (s : PolynomialRingsNs6 P Q) (m0 : 0 < M') (polynomial_rings_eq_of_matrix_lem_166 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', CoreArithmeticNs3162 M k Q y' F' ∧ CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := schemes_curves_eq_lem_772 h3 s
  obtain ⟨γ, g, sp, cg⟩ := schemes_curves_prop_lem_1164 h3 (schemes_curves_eq_lem_772 h3 s) (coprime_eq_lem_38 t) (coprime_eq_lem_38 w) i (matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 L.2.1 u) m) M' m0 polynomial_rings_eq_of_matrix_lem_166
  have i' := matrix_mem_lem_130 (matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g)) i) (coprime_exists_lem_14 h3 m)
  have q : matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * Q'.a * k⁻¹ * k = matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * Q'.a := by rw [mul_assoc, core_arithmetic_mem_lem_1310 h3 m.1, mul_one]
  have v := prime_spectrum_fin_place_log_height_ne_zero_lem Q' (Nat.coprime_one_left p) (matrix_linear_mem_lem_924 g)
  rw [← q, core_arithmetic_eq_lem_4192] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, core_arithmetic_mem_lem_406 h3 m.1 ▸ matrix_linear_iff_lem_722 h3 core_arithmetic_mem_lem_1244 u m m i' (by rw [one_mul, q]; exact matrix_linear_eq_lem_3248 l cg), i'.2.2⟩,
    schemes_curves_eq_lem_24 t v⟩, sp⟩
theorem core_arithmetic_exists_lem_284 (L : ConvexMeasureSitesNs p M) (r : CoreArithmeticNs3162 M k P y F) (s : PolynomialRingsNs6 P Q) : ∃ y' F', CoreArithmeticNs3162 M k Q y' F' :=
  (core_arithmetic_exists_of_coprime_lem_2 h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem core_arithmetic_exists_lem_928 {i : ℕ} (l : 3 ∣ M) (r : CoreArithmeticNs3162 M k P y F) (v : CombinatoricsGraphNs820 (p ^ i) P Q) (r' : CoreArithmeticNs3162 M k' Q y' F') :
    ∃ α ∈ CoreArithmeticNs1650 D i M (k' * k⁻¹), y' = mvpoly_poly_eq_lem_4 α y ∧ F' * coeff_deg_sum_mem_lem α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', linear_recurrence_eq_lem_320, (t1 : y' = _), (t2 : a' * k' = _), (matrix_linear_le_lem_2088 : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, linear_recurrence_eq_lem_486, (s1 : _ = mvpoly_poly_eq_lem_4 β y), (s2 : _ = _ * (a * k)), (witt_subspace_eq_lem_2272 : _ = F)⟩ := schemes_curves_eq_lem_1018 w
  obtain ⟨α, linear_recurrence_eq_lem_500, r1, r2, matrix_linear_le_lem_238⟩ := v
  have q : matrix_linear_prop_lem_860 p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, matrix_eq_lem_1392, matrix_eq_lem_1392, mul_assoc, mul_assoc]
  have i := matrix_linear_mem_lem_1602 h3 (matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 l u) m) (q ▸ matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 l u') m')
  exact ⟨β' * α * β, ⟨core_arithmetic_eq_of_coprime_lem (mul_right_comm d' _ d ▸ complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_486) (c'.mul_left c) i, matrix_linear_iff_lem_722 h3 u u' m m' i (q ▸ artin_galois_eq_lem_6518)⟩,
    by rw [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_9512, t1, r1, s1], by rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_le_lem_2088, matrix_linear_le_lem_238, witt_subspace_eq_lem_2272]⟩
theorem core_arithmetic_exists_lem_144 (l : 3 ∣ M) (r : CoreArithmeticNs3162 M k P y F) (u : ArtinGaloisNs1958 P c x h) : ∃ F₀, c.ArtinGaloisNs2186 x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨γ, g, rfl, t⟩ := (core_arithmetic_iff_lem_1044 h3 (k := 1) ⟨three_pos, dvd_rfl, matrix_linear_eq_lem_12938 h3⟩ ⟨core_arithmetic_mem_lem_1244, _, matrix_mem_lem_130 (core_arithmetic_mem_lem_1298 l v) m, by rwa [mul_one]⟩).1
    ⟨core_arithmetic_mem_lem_1244, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, matrix_mem_lem_166 g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev polynomial_rings_eq_lem_2610 (Z : IsPolynomialRingsEqPred490 e.s.N e.w.V) : IsPolynomialRingsEqPred490 e.s.N ℂ := e.w.V.subtype ∘ Z
theorem matrix_iff_lem_108 {s : PolynomialRingsNs1658} {F : MatrixLinearNs718 s D} {z} : PolynomialRingsNs8 s (ex s.H (-z) * F) 0 y ↔ PolynomialRingsNs8 s F z y := by rw [PolynomialRingsNs8, neg_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, Matrix.one_mul, PolynomialRingsNs8]
theorem core_arithmetic_prop_lem_3518 (lx : IsPolynomialRingsExistsPred156) {s : PolynomialRingsNs1658} {F : MatrixLinearNs718 s D} {q : CoreArithmeticNs1920 s.s.N ℂ} (h : PolynomialRingsNs8 s F 0 y) (a : Lie.MatrixLinearNs34 s.H.L q) (f : CoreArithmeticNs3732 s.H s.μ q) :
    PolynomialRingsNs8 s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem core_arithmetic_eq_lem_3952 (lx : IsPolynomialRingsExistsPred156) {s : PolynomialRingsNs1658} {F F' : MatrixLinearNs718 s D} (h : PolynomialRingsNs8 s F 0 y) (h' : PolynomialRingsNs8 s F' 0 y) : ∃ q : CoreArithmeticNs1920 s.s.N ℂ, CoreArithmeticNs3732 s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem matrix_iff_lem_40 (o : c.ArtinGaloisNs2186 x y F) : PolynomialRingsNs8 e.toPolynomialRingsNs1658 F 0 y :=
  ⟨matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o), by rw [neg_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem core_arithmetic_iff_lem_42 (lx : IsPolynomialRingsExistsPred156) (u : ArtinGaloisNs1958 P c x h) (q : g * h = κ) (t : Lie.MatrixLinearNs34 e.H.L κ) : PolynomialRingsNs8 e.toPolynomialRingsNs1658 (g * P.E) 0 P.y ↔ CoreArithmeticNs3732 e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := schemes_curves_exists_lem_172 u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := core_arithmetic_eq_lem_3952 lx (F' := κ * F) (matrix_iff_lem_40 o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [matrix_linear_mem_lem_1272 o v]
  · obtain ⟨d, -, α, hk, (s : _ = mvpoly_poly_eq_lem_4 α y), -, (r : _ = h * F)⟩ := schemes_curves_eq_lem_1018 w
    exact s ▸ (lx D _ _ _ (core_arithmetic_prop_lem_3518 lx (matrix_iff_lem_40 o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem core_arithmetic_iff_lem_350 : CoreArithmeticNs3732 e.H e.μ (IsNormLePred22 e j) ↔ CoreArithmeticNs3732 e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => IsCoreArithmeticEqPred1214 f _⟩
theorem core_arithmetic_exists_lem_650 (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) val_le_of_mvpoly_poly_lem)
theorem poly_supp_coeff_exists_lem (s : CoreArithmeticNs3798 e B z) : ∃ Z, z = polynomial_rings_eq_lem_2610 e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z IsConvexMeasureExistsPred82 using fun i => (polynomial_rings_iff_of_mvpoly_poly_lem_2 (e := e.toLoc) (t := ⟨z i, (e.matrixDetDef_36 _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (submoduleAbsDef_2 (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (core_arithmetic_exists_lem_650 B).ge)
  obtain rfl : z = polynomial_rings_eq_lem_2610 e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (IsConvexMeasureExistsPred82 i)
  have := Matrix.map_injective Subtype.val_injective (((matrix_eq_zero_lem_38 e.w.V.subtype).symm.trans s.1).trans (map_zero (IsNormLePred22 e)).symm)
  rw [L.matrix_linear_eq_zero_lem_1314, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ tensorLiouvilleDef_20))⟩
theorem abs_sum_mem_lem_6 (t : ad e.H.L _ Z ^ 3 = 0) : CoreArithmeticNs3798 e B (polynomial_rings_eq_lem_2610 e ((p : e.w.V) ^ B • Z)) :=
  ⟨(matrix_eq_zero_lem_38 _).trans ((congrArg (IsNormLePred22 e) (artin_galois_eq_lem_8278 t _)).trans (map_zero _)), fun i => (polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (dvd_mul_right _ (Z i))).trans_eq (core_arithmetic_exists_lem_650 B)⟩
theorem core_arithmetic_prop_lem_2036 {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    MatrixLinearNs814 (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (schemes_curves_ne_zero_lem_78 ev (ψ f))
variable (e) in
structure WittSubspaceNs580 : Prop extends SchemesCurvesNs264 e where
  lx : IsPolynomialRingsExistsPred156
  norm_sum_eq_lem_28 : ∀ {P Q : ArtinGaloisNs1088 e}, ArtinGaloisNs2082 P Q → ArtinGaloisNs2082 Q P ∧ ∀ c x h c' x' h', ArtinGaloisNs1958 P c x h → ArtinGaloisNs1958 Q c' x' h' → IsUnit h → CoreArithmeticNs3732 e.H e.μ (h⁻¹ * h') → CoreArithmeticNs1734.Eq P Q
namespace WittSubspaceNs580
variable (E : WittSubspaceNs580 e)
include E
theorem tac_step_4 : ArtinGaloisNs636 e.H e.μ e.w.V := (E.K ⊤).tac_step_4 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem coreArithmeticDef_584 : MatrixLinearNs1610 p (Ideal.span {(p : e.w.V)}) p := ideal_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 E.core_arithmetic_eq_lem_106 E.v
theorem val_mem_lem {x'} (u : ArtinGaloisNs1958 P c x h) (v : ArtinGaloisNs1958 P c' x' h') : ∃ j, IsArtinGaloisNeZeroPred6 e.H ⊤ j ∧ CoreArithmeticNs3732 e.H e.μ j ∧ h = h' * IsNormLePred22 e j := by
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := (E.hk P c _ _ u 1 matrix_mem_lem_256).2 _ _ _ ((schemes_curves_mem_lem_272 P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, ideal_zmod_eventually_lem, rfl⟩ := (MatrixLinearNs1452.core_arithmetic_eq_of_inj_lem_56 (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge mvpolyPolyDef_950
  exact ⟨j, (E.polynomial_rings_eq_lem_90 e.ι ideal_zmod_eventually_lem).1, core_arithmetic_iff_lem_350.1 core_arithmetic_eq_lem_9840, prop_fld_68⟩
theorem mvpolyPolyIdealDef_138 (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : IsArtinGaloisNeZeroPred6 e.H ⊤ j) (u : ArtinGaloisNs1958 Q c x (h * IsNormLePred22 e j)) :
    PolynomialRingsNs8 e.toPolynomialRingsNs1658 (h⁻¹ * Q.E) (polynomial_rings_eq_lem_2610 e Z) Q.y ↔ CoreArithmeticNs3732 e.H e.μ (ex e.H (-Z) * j) := by
  rw [← matrix_iff_lem_108, ← Matrix.mul_assoc, ← core_arithmetic_iff_lem_350]
  exact core_arithmetic_iff_lem_42 E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.tac_step_4.linear_recurrence_eq_lem_504 e.w.V.subtype (-Z)).symm) (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 (Λ := ⊤) E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) fun _ _ => trivial) a) _).1
theorem eq (n : ArtinGaloisNs2082 P Q) (l : SchemesCurvesNs922 P h) (l' : SchemesCurvesNs922 Q h) : CoreArithmeticNs1734.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (IsNormLePred22 e)
  refine (E.norm_sum_eq_lem_28 n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 f _) ((isUnit_iff_isUnit_det _).1 t)) (IsCoreArithmeticEqPred1214 f' _)
theorem mvpoly_poly_le_of_submodule_lem (t : ad e.H.L _ Z ^ 3 = 0) (l : SchemesCurvesNs922 P h) (s : MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q) : SchemesCurvesNs922 Q (h * ex e.H (polynomial_rings_eq_lem_2610 e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := core_arithmetic_exists_lem_238 s.1
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := E.val_mem_lem v u
  have w := linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (linear_recurrence_eq_lem_872 (y.polynomial_rings_eq_lem_90 E.v (E.K ⊤) (IsAnalyticLtPred v.1)).1)
  obtain rfl : g = h * IsNormLePred22 e (j * r * Y⁻¹) := by
    rw [← (E.core_arithmetic_eq_lem_21936 (k := g) (IsAnalyticLtPred v.1) y).2, matrix_linear_le_lem_238, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.tac_step_4.linear_recurrence_eq_lem_504]
  refine ⟨i.mul (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_8690 (Λ := ⊤) E.tac_step_4 t fun _ _ => trivial) _).1.1, c', z', _,
    (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 (Λ := ⊤) E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) fun _ _ => trivial) w).1, (E.mvpolyPolyIdealDef_138 t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (inj_eq_lem_154 E.tac_step_4 t), one_mul]
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (t : ad e.H.L _ Z ^ 3 = 0) (l : SchemesCurvesNs922 P h) (s : MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q) (s' : MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q') : CoreArithmeticNs1734.Eq Q Q' :=
  E.eq (E.trans (E.norm_sum_eq_lem_28 s.1).1 s'.1) (E.mvpoly_poly_le_of_submodule_lem t l s) (E.mvpoly_poly_le_of_submodule_lem t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : IsArtinGaloisNeZeroPred6 e.H ⊤ j) (f : CoreArithmeticNs3732 e.H e.μ j) (u : ArtinGaloisNs1958 P c x (h * IsNormLePred22 e j))
    (y : SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : CoreArithmeticNs3732 e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q) ∧ ∀ Q, MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q → ArtinGaloisNs1958 Q c x' (h * IsNormLePred22 e (j * Y⁻¹)) := by
  have y : T e.toLoc (complex_analytic_eq_lem_4 c) x x' Y := ⟨p, core_arithmetic_eq_lem_21396 E.core_arithmetic_eq_lem_106, y⟩
  obtain ⟨Q, r, v⟩ := schemes_curves_exists_lem_166 E.core_arithmetic_eq_lem_106 u (schemes_curves_iff_lem_26.1 y.core_arithmetic_le_lem_36) (h * IsNormLePred22 e (j * Y⁻¹))
  have s : MatrixLinearProductsNs P h (polynomial_rings_eq_lem_2610 e Z) Q := ⟨core_arithmetic_eq_lem_1368 r (by rwa [map_mul, ← mul_assoc, (E.core_arithmetic_eq_lem_21936 (IsAnalyticLtPred u.1) y).1]) v y,
    (E.mvpolyPolyIdealDef_138 t i (linear_recurrence_eq_lem_954 a (linear_recurrence_eq_lem_872 (y.polynomial_rings_eq_lem_90 E.v (E.K ⊤) (IsAnalyticLtPred u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => matrix_linear_iff_lem_538 v (E.matrix_linear_eq_of_mvpoly_poly_lem_8 t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem sumDef_340 (artin_galois_eq_lem_4584 : IsMvpolyPolyFinrankExistsPred30) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : ConvexMeasureSitesNs p M) (u : ArtinGaloisNs1958 P c (constantCoeff.comp ψ) h)
    {i f₀} (co : CoreArithmeticNs3762.SchemesCurvesNs6 c i f₀) {n f} (polynomial_rings_iff_lem_218 : PolynomialRingsNs232 C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      PolynomialRingsNs6 P Q → ArtinGaloisNs1958 Q c (ev.toRingHom.comp ψ) h' → CoreArithmeticNs3162 M k Q y F → CoreArithmeticNs3762.CoreArithmeticNs812 e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.core_arithmetic_eq_lem_106
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, CoreArithmeticNs3162 M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (core_arithmetic_exists_lem_284 h3 L v (schemes_curves_eq_lem_772 h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := core_arithmetic_exists_lem_144 h3 L.2.1 r u
  obtain ⟨a, matrix_eq_lem_2602, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (matrix_iff_lem_14 L.1) (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o)) ((matrix_linear_ne_zero_lem_240 y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.matrix_linear_eventually_lem_124 matrix_eq_lem_2602 u.1 (L.2.1.trans l) c1 complex_analytic_ne_zero_lem_18 v
  have ideal_iff_lem_78 : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ MatrixLinearNs1352.IsIdealCoeffSumIffPred σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), MatrixLinearNs1352.submodule_iff_lem_6]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨combinatorics_graph_prop_lem_2, h3⟩ (IsAnalyticLtPred matrix_eq_lem_2602) (IsAnalyticLtPred u.1) O.ul (MatrixLinearNs1352.matrix_linear_prop_of_ideal_lem_24 E.v.2) ((ideal_iff_lem_78 _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (ideal_iff_lem_78 _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : MatrixLinearNs814 ξ (constantCoeff.comp χ) := schemes_curves_iff_lem_26.1 (ideal_lt_lem (core_arithmetic_eq_lem_21396 h3).core_arithmetic_le_lem_36 fun r => by simpa using (ideal_iff_lem_78 _).1 (x1 r))
  obtain ⟨i', f', artin_galois_eq_zero_lem_818, -, fn⟩ := e.val_fld_2590.fn _ a matrix_eq_lem_2602
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((artin_galois_eq_lem_4584 D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.matrixDetDef_36
    ⟨polynomial_rings_iff_lem_218.1, polynomial_rings_iff_lem_218.2.1, fun γ g => polynomial_rings_iff_lem_218.2.2 γ (core_arithmetic_le_lem_6248 l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := core_arithmetic_exists_of_coprime_lem_2 h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := core_arithmetic_exists_lem_144 h3 L.2.1 r₂ v'
  obtain ⟨h_step_hyp_54190, o₁, -⟩ := core_arithmetic_exists_lem_144 h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (core_arithmetic_iff_lem_1044 h3 L r₂).1 r₁
  obtain ⟨val_fld_48, h_step_hyp_10224, s', n'⟩ := matrix_linear_exists_lem_104 s (matrix_linear_eq_lem_13726 sp)
  obtain ⟨h_step_hyp_9224, s₂, -⟩ := O.on val_fld_48 _ _ s'
  rw [matrix_linear_ne_zero_lem_240] at s₂
  have n₂ := n'.euclidDef ((n0.euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114).euclidDef ((core_arithmetic_prop_lem_2036 χ ev).euclidDef MatrixLinearNs814.core_arithmetic_eq_lem_114))
  obtain rfl := E.inj matrix_eq_lem_2602 u.1 O n₂ (witt_eq_of_prime_lem_20 s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [core_arithmetic_eq_lem_21138 L.2.1 polynomial_rings_iff_lem_218 g (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (artin_galois_eq_zero_lem_818 _ _ _ s').1.2.1)]
end WittSubspaceNs580

variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsArtinGaloisExistsPred504) (lx : IsPolynomialRingsExistsPred156)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx
theorem idealDef_134 : IsPrimePrimeExistsPred fun e _ => WittSubspaceNs580 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_1400 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem sumDef_340 (artin_galois_eq_lem_4584 : IsMvpolyPolyFinrankExistsPred30) : IsMatrixLinearExistsPred626 := fun D C g s => (idealDef_134 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).sumDef_340 artin_galois_eq_lem_4584 L u co⟩
theorem nat_deg_exists_lem_2 : MatrixStruct18 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := idealDef_134 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => core_arithmetic_iff_lem_1044 E.core_arithmetic_eq_lem_106 L r, fun Q s _ => core_arithmetic_exists_lem_284 E.core_arithmetic_eq_lem_106 L r s,
    fun _ _ _ _ _ => core_arithmetic_exists_lem_928 E.core_arithmetic_eq_lem_106 L.2.1 r⟩, fun P h mvpoly_poly_le_of_submodule_lem => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, core_arithmetic_mem_lem_1244, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id mvpoly_poly_le_of_submodule_lem
  have a : IsArtinGaloisNeZeroPred6 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (core_arithmetic_iff_lem_42 lx (matrix_linear_iff_lem_538 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (polynomial_rings_prop_lem_392 a _).1).2 (IsCoreArithmeticEqPred1214 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem s
  rw [pow_one]
  have t := artin_galois_eq_lem_8278 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := absDef (E.K ⊤) (IsAnalyticLtPred u.1) E.coreArithmeticDef_584 x (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) fun _ _ => trivial) a) (matrix_det_dvd_lem f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.mvpoly_poly_le_of_submodule_lem t mvpoly_poly_le_of_submodule_lem s, fun _ => E.matrix_linear_eq_of_mvpoly_poly_lem_8 t mvpoly_poly_le_of_submodule_lem s⟩⟩

end PureShimura.CoreArithmeticNs1968.T
