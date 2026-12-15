import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over IsDisjointExistsPred12)
open Ideal (mem_span_singleton)
open PureShimura.SchemesCurvesNs588 (combinatorics_graph_eq_lem_798)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem core_arithmetic_eq_of_matrix_lem_308 {n l m m' : ℕ} {H : ArtinGaloisNs1828 n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'}
    {x y g} {d : ι → MatrixLinearRingNs4 A} {u : A →+* B} {δ : MatrixLinearRingNs4 B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, IsSumEqPred30 H a b (d i) x y g) : IsSumEqPred30 H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → IsPolynomialRingsEqPred490 n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← matrix_sum_eq_lem_132, ← L.matrix_linear_eq_zero_lem_1314, ← L.sum_mem_lem_2116]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : CoreArithmeticNs1920 n A => c i • z.map u) (h i)

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {α β : CoreArithmeticNs1920 D.n ℚ} {L L' N : ℕ}
  {a a' c : CoreArithmeticNs3552 e L} {b : CoreArithmeticNs3552 e L'} {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {U V : mvpolyPolySuppDef_14 e} {γ : matrixLinearDef_768 D.n}
theorem core_arithmetic_mem_lem_76 : CoreArithmeticNs170 D p 1 := ⟨1, Nat.coprime_one_left p, complex_analytic_ne_zero_lem_18⟩
theorem abs_exists_lem_388 {z} (s : z ∈ U.CoreArithmeticStepNs2) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem core_arithmetic_prop_of_abs_lem_38 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) {x x' Γ} (h : U.CoreArithmeticNs3878 {z | ∃ α y, AbsVariant e N α y ∧
    CoreArithmeticNs1322 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : ArtinGaloisNs2456 e N a a' κ U.j x x' Γ :=
  fun i f k => (sumZmodDef_10 p _ _ U (core_arithmetic_eq_lem_20546 w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => schemes_curves_dvd_lem_10 e.toLoc (by
    have := artin_galois_eq_lem_8756 (e.ι.comp z) U.j x x' Γ f
    rw [abs_exists_lem_388 s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem core_arithmetic_prop_lem_1404 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) {x x' Γ} (h : CoreArithmeticNs2402 a b x x' Γ) (k : MatrixLinearNs1720 p A) (u : U.S →+* A) :
    CoreArithmeticNs2402 a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := sum_eq_lem_1098 p _ _ U (core_arithmetic_eq_lem_20546 w _)
  core_arithmetic_eq_of_matrix_lem_308 (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem CoreArithmeticNs1070.pull {x π} (h : CoreArithmeticNs1070 a U x) (k : MatrixLinearNs2814 U V π) : CoreArithmeticNs1070 a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.combinatoricsGraphDef_306 z).trans u)⟩
theorem CoreArithmeticNs1898.pull (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) {x x' Γ π} (F : CoreArithmeticNs1898 a N a' κ U x x' Γ) (k : MatrixLinearNs2814 U V π) :
    CoreArithmeticNs1898 a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (det_abs_le_lem_6 π).symm⟩,
    ((sumZmodDef_10 p _ _ U (core_arithmetic_eq_lem_20546 w _)).2 V π k).1 _ F.deriv_norm_integral_le_lem_2, core_arithmetic_prop_lem_1404 w sum_eq_lem_1098 F.fl V.pad π⟩
theorem core_arithmetic_eq_lem_17738 {ξ val_fld_48 Γ} (h : IsNormLePred52 L κ κ') (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) : CoreArithmeticNs1322 e N a a' κ' α y ξ val_fld_48 Γ := ⟨t.1, core_arithmetic_dvd_lem_168 t.2.1 h, t.2.2⟩
theorem CoreArithmeticNs1898.polynomial_rings_eq_lem_78 {x x' Γ} (F : CoreArithmeticNs1898 a N a' κ U x x' Γ) (h : IsNormLePred52 L κ κ') : CoreArithmeticNs1898 a N a' κ' U x x' Γ :=
  ⟨F.nb, F.deriv_norm_integral_le_lem_2.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, core_arithmetic_eq_lem_17738 h t⟩, F.fl⟩
theorem core_arithmetic_exists_lem_926 {ξ val_fld_48 Γ E} (k : ∀ q, CoreArithmeticNs816 q 1 κ) (t : CoreArithmeticNs1322 e N a a' κ α y' ξ val_fld_48 Γ) (o : a.ArtinGaloisNs2186 ξ y E) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L, CoreArithmeticNs1322 e N a a' κ (α * submoduleDef_162 γ) y ξ val_fld_48 Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ complex_analytic_prop_lem_10 t1 (matrix_linear_mem_lem_924 g), ?_, _, F', o, by rwa [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192], by
    rw [matrix_eq_lem_2252, matrix_eq_lem_2290, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [matrix_eq_lem_1392]
  exact core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_976 γ) t2) (by simpa only [mul_one] using matrix_linear_eq_lem_10978 k (matrix_eq_of_prime_lem_30 g combinatorics_graph_prop_lem_2))
theorem core_arithmetic_lt_lem_362 {ξ val_fld_48 Γ} (l : 3 ∣ L) (k : κ ∈ matrix_linear_exists_lem_1216 D p 3) (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) : CoreArithmeticNs3762.Eqv p 3 α 1 :=
  polynomial_rings_prop_of_abs_lem_30 three_pos (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_3248 l t.2.1) (by rw [convex_measure_eq_lem_3208]; exact k.2.1))
theorem core_arithmetic_prop_lem_2022 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.ArtinGaloisNs2186 ζ y' E)
    (t : CoreArithmeticNs1322 e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : CoreArithmeticNs1322 e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := schemes_curves_exists_lem_164 h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := matrix_linear_eq_lem_11594 k u
  rw [← matrix_linear_ne_zero_lem_240 y', ← s] at u'
  obtain ⟨_, r, q⟩ := schemes_curves_exists_lem_164 h3 l o u'
  rw [matrix_linear_ne_zero_lem_240] at r
  rw [matrix_linear_eq_lem_11686 h3 l r v', matrix_mem_lem_142, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem core_arithmetic_prop_lem_3276 (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {η g ξ ζ Γ} (o : Over c a' η g (submoduleDef_162 γ)) (t : CoreArithmeticNs1322 e N a c κ α y ξ ζ Γ) :
    CoreArithmeticNs1322 e N a a' (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * κ) (submoduleDef_162 γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := schemes_curves_exists_lem_164 h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 k) t1, by rw [matrix_eq_lem_1392]; exact matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ) t2, F, E, v, by rwa [core_arithmetic_eq_lem_9512], by
    rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem matrix_eq_lem_2006 {s ν} (h : s ∈ IsMeasurableAbsEqZeroPred2 e) : ConvexMeasureCellNs6 e.artinGaloisDef_1360 (coeffDef_30 p e.H e.μ _) (coeffDef_30 p e.H e.μ _) (s * cont_eq_lem_108 p e.H e.μ N ν e.W) := by
  rw [ConvexMeasureCellNs6, Matrix.map_mul, h.2, schemes_curves_eq_lem_3718]
  obtain ⟨s, rfl⟩ := abs_exists_lem_176 h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def IsSumExistsPred8 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, MatrixLinearNs1720 p A → Lift p φ →
  CoreArithmeticNs3762.Lift a ψ → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a ψ).map x))
theorem coreArithmeticDef_20 (ty : IsPolynomialRingsEqPred130) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred112) : IsSumExistsPred8 := schemes_curves_eq_lem_2998 (toE (toP ty)) <| schemes_curves_eq_lem_2998 coreArithmeticDef_926 <| abelianHeightsDef_230 fun D C p _ e _ h3 _ coreArithmeticDef_926 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((coreArithmeticDef_926 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((coreArithmeticDef_926 L a m).2 ψ l').1 A _ _ _ _ (PureShimura.SchemesCurvesNs588.core_arithmetic_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 (by omega) pa) (PureShimura.SchemesCurvesNs588.ideal_le_lem_62 l l')).2 Y t).2.1
  refine schemes_curves_eq_lem_1380 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← det_abs_le_lem_6, ← det_abs_le_lem_6, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p A)) = (1 : CoreArithmeticNs1920 _ A).map (Ideal.Quotient.mk (polynomial_rings_eq_lem_4420 p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def IsCoreArithmeticMemPred20 : Prop := IsPrimePrimeExistsPred fun e _ => IsPrimePrimeLtPred e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, CoreArithmeticNs1898 a N a' κ U x x' Γ → CoreArithmeticNs782 a a' x x' Γ ∧
  ∀ φ, CoreArithmeticNs3762.Lift a' φ → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ ((e.Φ a' φ).map x'))
theorem mvpoly_poly_mem_lem_130 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (h : IsSumExistsPred8) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred112) (fb : IsFinrankExistsPred178) (cn : IsSchemesCurvesIffPred44) (cm : IsSchemesCurvesEqPred224) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) : IsCoreArithmeticMemPred20 :=
  schemes_curves_eq_lem_2998 h <| schemes_curves_eq_lem_2998 coreArithmeticDef_926 <| schemes_curves_eq_lem_2998 (toE (toP fb)) <| schemes_curves_eq_lem_2998 (toE (toP cn)) <| schemes_curves_eq_lem_2998 (toE (toP cm)) <| schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <|
    abelianHeightsDef_230 fun D C p _ e _ h3 _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ cm _ cn _ fb _ coreArithmeticDef_926 _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := coreArithmeticDef_926 _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := coreArithmeticDef_926 _ a' m'
  obtain ⟨-, tensorPower, -, h_le_hyp_12734, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_eq_hyp_5822 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.artinGaloisDef_1360 U (core_arithmetic_eq_lem_20546 w _) h_le_hyp_12734
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, core_arithmetic_le_lem_3670, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', coreArithmeticDef_2204, -⟩, artin_galois_eq_lem_10278⟩ := fb _ _ _ h_eq_hyp_5822 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have deriv_norm_integral_le_lem_2 : U.CoreArithmeticNs3878 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ CoreArithmeticNs3732 e.H e.μ (G'.map z)} := F.deriv_norm_integral_le_lem_2.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, matrix_linear_eq_lem_9940, ⟨a1, a2, a3⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => inj_eq_lem_368 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.artinGaloisDef_1360 (z.comp I.x) tensorPower h_le_hyp_12734
    have v := ((c2 0 I).2 _ _ z Z tensorPower h_le_hyp_12734 q).1 (schemes_curves_exists_lem_158 a1.1 a2 (schemes_curves_eq_lem_3642 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := polynomial_rings_eq_lem_3516 _ ⟨_, l₁, matrix_linear_eq_lem_7702 coreArithmeticDef_2204 v⟩
    have := matrix_eq_lem_252 (matrix_eq_lem_252 (a3 _ ⟨_, l₀, matrix_linear_eq_lem_7702 g1 v⟩) (matrix_eq_lem_2006 (N := N) (ν := ν) hr)) (matrix_eq_lem_2564 mvpoly_poly_eq_lem_1986.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (inj_eq_lem_368 e.toLoc) matrix_linear_eq_lem_9940] at this
    refine ⟨?_, schemes_curves_exists_lem_158 mvpoly_poly_eq_lem_1986.1 polynomial_rings_eq_lem_4406 (schemes_curves_eq_lem_3642 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, sqrtNormIntegralDef, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, coreArithmeticDef_2204⟩
    (schemes_curves_eq_of_abs_lem_8 (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) U.pad.1 (artin_galois_eq_lem_10278 _ coreArithmeticDef_2204).1 fun i j r => artin_galois_le_lem_1608 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 deriv_norm_integral_le_lem_2 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, matrixLinearDef_936, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := matrix_eq_lem_252 (matrix_eq_lem_2564 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 _)) g1 (matrix_eq_lem_2564 u g2) φ z _ _ pb l matrixLinearDef_936
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_eq_hyp_5822 (fun i => combinatorics_graph_eq_lem_798 (schemes_curves_eq_lem_1126 u (core_arithmetic_le_lem_3670 _)) (F.fl _ _ _)) coreArithmeticDef_2204
      (matrix_eq_lem_252 (matrix_eq_lem_2564 u g2) (matrix_exists_lem_240 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 deriv_norm_integral_le_lem_2 fun _ _ o => o.1)) φ z _ _ pb l matrixLinearDef_936 ((k₁ _ sqrtNormIntegralDef).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (core_arithmetic_le_lem_1128 u')] at this
def IsCoreArithmeticEqPred1964 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsPrimePrimeLtPred e fun a => IsPrimePrimeLtPred e fun b => ∀ η g β, CoreArithmeticNs170 D p β → Over a b η g β → SchemesCurvesNs418 p η
theorem abs_lt_lem_380 (nb : ConvexMeasureNs918) (sp : IsSubmoduleAbsProdEventuallyPred) : IsCoreArithmeticEqPred1964 := schemes_curves_eq_lem_2998 nb <| schemes_curves_eq_lem_2998 sp <| abelianHeightsDef_230 fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem abs_lt_lem_142 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred112) (mvpolyPolyIdealDef_138 : IsInjMemPred2) (f1 : IsCoreArithmeticMemPred20) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) (hc : IsMatrixLinearExistsPred500) (measurableDef_2 : IsCoreArithmeticEqPred1964) (up : IsMatrixLinearEqPred2020) : IsMatrixLinearExistsPred380 :=
  schemes_curves_eq_lem_2998 coreArithmeticDef_926 <| schemes_curves_eq_lem_2998 mvpolyPolyIdealDef_138 <| schemes_curves_eq_lem_2998 f1 <| schemes_curves_eq_lem_2998 IsMvpolyPolyCoeffNeZeroPred <| schemes_curves_eq_lem_2998 hc <| schemes_curves_eq_lem_2998 measurableDef_2 <| schemes_curves_eq_lem_2998 up <|
    abelianHeightsDef_230 fun D C p _ e _ h3 _ up _ measurableDef_2 _ hc _ ⟨E₀, IsMvpolyPolyCoeffNeZeroPred⟩ _ f1 _ mvpolyPolyIdealDef_138 _ coreArithmeticDef_926 M matrixDef_390 a m a' m' N κ U x x' Γ F => by
  have P := core_arithmetic_prop_of_abs_lem_38 w sumZmodDef_10 F.deriv_norm_integral_le_lem_2
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((mvpolyPolyIdealDef_138 _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M matrixDef_390 a m a' m' N κ U x x' Γ F).1, (f1 M matrixDef_390 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M matrixDef_390 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w sumZmodDef_10 sum_eq_lem_1098,
    fun b coreArithmeticDef_2492 c polynomial_rings_eq_of_matrix_lem_166 γ k η g η' g' o o' A _ z ζ matrix_deriv_coeff_eq_lem complexAnalyticDef_58 => ?_⟩
  · rw [← u, ← artin_galois_eq_lem_8756, artin_galois_le_lem_1608 (core_arithmetic_eq_lem_20546 w _) sumZmodDef_10 F.deriv_norm_integral_le_lem_2 (g := 0) fun v s ⟨α, y, o, t⟩ => inj_eq_lem_368 _ ((artin_galois_eq_lem_8756 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [abs_exists_lem_388 s, h α y _ _ _ (IsMatrixLinearMemPred30 IsMvpolyPolyCoeffNeZeroPred matrixDef_390 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_eq_hyp_9622, h4⟩ := complexAnalyticDef_134 p _ _ U.S η combinatorics_graph_prop_lem_2 ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ (measurableDef_2 M matrixDef_390 c polynomial_rings_eq_of_matrix_lem_166 M matrixDef_390 a' m' η g 1 core_arithmetic_mem_lem_76 o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ matrix_deriv_coeff_eq_lem complexAnalyticDef_58
  have hm : MatrixLinearNs2814 U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w sumZmodDef_10 sum_eq_lem_1098 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := coreArithmeticDef_926 _ c polynomial_rings_eq_of_matrix_lem_166
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_eq_hyp_9622, ?_⟩
  rw [← h_eq_hyp_9622] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, sum_iff_lem_76 (core_arithmetic_le_lem_1128 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.deriv_norm_integral_le_lem_2.mono fun s _ ⟨α, r, q, t⟩ => ⟨submoduleDef_162 γ * α, r, coprime_exists_lem_6 k q, ?_⟩, fun φ φ' d => combinatorics_graph_eq_lem_798 (combinatorics_graph_eq_lem_798 (F'.fl φ (.id _) d)
    (schemes_curves_eq_lem_1126 u (schemes_curves_prop_lem_438 (k₀ _ l₀).1 o h1 y φ₀ _ d))) (schemes_curves_prop_lem_438 (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c polynomial_rings_eq_of_matrix_lem_166 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine core_arithmetic_prop_lem_3276 h3 l k o' (core_arithmetic_prop_lem_2022 h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (core_arithmetic_le_lem_1128 u), Matrix.map_mul] at t

theorem polynomial_rings_exists_lem_350 {d} (c : d.Coprime p) (h : ArtinGaloisNs3002 D D d β) (k : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : AbsVariant e 0 (submoduleDef_162 γ) (mvpoly_poly_eq_lem_4 β D.y₀) :=
  ⟨d, β, submoduleDef_162 γ * β, 1, 0, c, h, one_mul d ▸ complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 k) h, rfl, ⟨⟨0, complex_analytic_ne_zero_lem_18⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.sum_eq_zero_lem_176, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [matrix_mem_lem_142, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, complex_analytic_ne_zero_lem_18, zero_mem _,
    fun x _ => by rw [L.sum_eq_zero_lem_176, zero_mulVec], by simp⟩
theorem absDef_436 (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (polynomial_rings_iff_lem_218 : IsMatrixLinearExistsPred380) (on : IsMatrixLinearNeZeroPred4) : MatrixLinearNs310 := schemes_curves_eq_lem_2998 polynomial_rings_iff_lem_218 <| schemes_curves_eq_lem_2998 on <|
    abelianHeightsDef_230 fun D C p _ e _ h3 _ on _ polynomial_rings_iff_lem_218 M matrixDef_390 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine core_arithmetic_prop_of_abs_lem_38 w sumZmodDef_10 (F₁.deriv_norm_integral_le_lem_2.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (polynomial_rings_iff_lem_218 M matrixDef_390 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (abs_exists_lem_388 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, matrix_linear_le_lem_2040, -, -, -, core_arithmetic_le_lem_1704⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := core_arithmetic_exists_lem_926 (fun _ => core_arithmetic_mem_lem_518 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [matrix_linear_eq_lem_11686 h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨core_arithmetic_lt_lem_362 l k₁ t, M, matrixDef_390, a, m, a₁, m₁, U, x, x₁, _, F₁.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 t2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 t2) t⟩
    ⟨core_arithmetic_lt_lem_362 l k₂ t₂, M, matrixDef_390, a, m, a₂, m₂, U, x, x₂, _, F₂.polynomial_rings_eq_lem_78 (matrix_eq_lem_450 s2), z, s, core_arithmetic_eq_lem_17738 (matrix_eq_lem_450 s2) t₂⟩
    M matrixDef_390 a₁ m₁ M matrixDef_390 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [core_arithmetic_eq_lem_9512, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704] at v₂
  refine ⟨submoduleDef_162 γ, _, polynomial_rings_exists_lem_350 cd hb' k, matrix_linear_mem_lem_924 k, ?_, E₁, E₂, schemes_curves_eq_lem_658 matrix_linear_le_lem_2040 core_arithmetic_le_lem_1704 ▸ v₁, v₂, ?_⟩
  · have := matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 k₁.2.2) (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ) (matrix_eq_lem_450 t2)) (matrix_eq_lem_1392 (p := p) (submoduleDef_162 γ) α ▸ s2))
    rwa [mul_assoc, core_arithmetic_mem_lem_406 h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : ArtinGaloisNs1316 e => z * coeff_deg_sum_mem_lem α⁻¹) w₂
    simp only [matrix_eq_lem_2252, Matrix.mul_assoc, matrix_linear_eq_lem_3484 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end PureShimura.ArtinGaloisNs1838
