import Proofs.CoreArithmetic.YPrimePred36

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries IsLocalRing
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 matrix_linear_le_lem_816 det_eq_lem sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 hiding polynomial_rings_eq_lem_7404
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p N M L : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {P Q U U' : ArtinGaloisNs1088 e} {h : CoreArithmeticNs1920 e.s.N e.K} {r : PolynomialRingsNs1660 e.toLoc}
  {G k k' : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)} {c c' : ComplexAnalyticNs64 e.w 𝒞 e.s 3} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {F F' : ArtinGaloisNs1316 e}
theorem matrix_eq_zero_lem_160 (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) (f : CoreArithmeticNs3762.Frame e.s y F) (q : F * coeff_deg_sum_mem_lem α = F * coeff_deg_sum_mem_lem β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (core_arithmetic_le_lem_4224 (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.matrix_linear_eq_of_matrix_lem_1158, ← L.matrix_eq_lem_400]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, PureShimura.mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mul_sub, sub_eq_zero] using congrFun₂ q a j : PureShimura.mvpoly_poly_eq_lem_10 _ = 0) l)) i)
theorem core_arithmetic_eq_lem_6742 {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {η g} (o : CoreArithmeticNs3762.Over a c η g α) : IsArtinGaloisNeZeroPred6 e.H ⊤ g.1 ∧ CoreArithmeticNs3732 e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.ArtinGaloisNs2186 x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.ArtinGaloisNs2186 x' y F) ∧ RingHom.comp x' η = x ∧ CoreArithmeticNs3762.Over a c η g 1 :=
  e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (matrix_iff_lem_14 (Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using q))) (matrix_linear_lt_lem_42 (matrix_linear_eq_lem_3546 o)) ((matrix_linear_ne_zero_lem_240 y).symm ▸ o)
theorem matrix_linear_exists_lem_470 (h3 : 3 < p) (q : M.Coprime p) {a : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : PolynomialRingsNs6 P U) (polynomialRingsDef_192 : P.a ∈ matrix_linear_exists_lem_1216 D p 3)
    (h_step_hyp_27776 : U.a ∈ matrix_linear_exists_lem_1216 D p 3) (h_eq_hyp_7248 : a.ArtinGaloisNs2186 x₀ P.y F₀) (o : a.ArtinGaloisNs2186 x y F₁) (n : MatrixLinearNs814 x₀ x) (s : c.ArtinGaloisNs2186 z y F) (s' : c.ArtinGaloisNs2186 z U.y F') :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, U.y = mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y ∧ F' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = F ∧ IsNormLePred52 (3 * M) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := schemes_curves_prop_lem_1164 h3 u MatrixLinearNs2828.core_arithmetic_eq_lem_114 MatrixLinearNs2828.core_arithmetic_eq_lem_114 polynomialRingsDef_192 h_step_hyp_27776 M
    (Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (core_arithmetic_eq_lem_4192 _ _).symm, (matrix_eq_lem_2290 γ).symm ▸ w, core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 polynomialRingsDef_192)
    (core_arithmetic_prop_of_prime_lem_8 e q g g' (matrix_linear_eq_of_coprime_lem_16 e q (matrix_linear_eq_lem_7406 e q g (coprime_exists_of_ideal_lem h_eq_hyp_7248 o n)) (matrix_linear_eq_lem_13726 (v ▸ v'))))) w'⟩
variable (E : SchemesCurvesNs264 e) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) {matrix_linear_eq_lem_308 : IsIdealExistsPred44} (core_arithmetic_eq_lem_9548 : MatrixLinearStruct158 matrix_linear_eq_lem_308 e.toLoc) {matrix_linear_eq_lem_3976 : IsIdealCoprimeIffPred2} (fd : IsPrimePropPred36 matrix_linear_eq_lem_3976 e)
include E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 fd
theorem ideal_prime_eq_zero_lem {a : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M)} (matrix_eq_lem_2602 : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : CoreArithmeticNs3762.Over a c η g 1) (u : IsUnit h.det)
    (wn : coreArithmeticDef_382 p e.H e.μ ⊤ G) (t : IsIdealPrimeValExistsPred2 c r P h G f k) (t' : IsIdealPrimeValExistsPred2 a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := mvpolyPolyIdealDef_138 p 1 _ _ combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E)
  have l := z.2.1 _ r.tensorPower.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_6742 o).1 f'))).symm⟩
  obtain ⟨φ', l', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, G₂, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ((fd _ _ a matrix_eq_lem_2602 c m η g 1 1 (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, polynomial_rings_le_lem_1128⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := polynomial_rings_prop_lem_528 E.core_arithmetic_eq_lem_106 (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, matrix_linear_eq_lem_11686 E.core_arithmetic_eq_lem_106 dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * mvpolyPolyDef_574 e (k.map constantCoeff) * mvpolyPolyDef_574 e ((g.1.map f').map constantCoeff) = h * mvpolyPolyDef_574 e ((k₁ * g.1.map f').map constantCoeff) :=
    matrix_linear_eq_of_matrix_lem_498 ((map_mul _ _ _).trans (matrix_linear_mem_lem_1272 s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have linear_recurrence_eq_lem_476 := (polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_6742 o).1 f') constantCoeff).1.1.mul_right_cancel (matrix_mem_lem_186 (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1
  have one := (E.K ⊤).mvpoly_poly_eq_lem (witt_subspace_eq_lem_834 e m l₀) E.matrix_eq_lem_36 (constantCoeff.comp f)
  have := (core_arithmetic_eq_lem_9548 ⊤ _ _ _ (witt_subspace_eq_lem_834 e m l₀) _ _ _ r.φ₁ _ _ G _ r.tensorPower.1 (wittPrimeDef_28 E mvpolyPolyIdealDef_138) (core_arithmetic_eq_lem_13326 a3 _ v) wn (polynomial_rings_prop_lem_392 a1 _) (wittSubspaceDef_846 polynomial_rings_le_lem_1128 _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ⟨G₂, witt_subspace_prop_lem_278 e (E.K ⊤) m l' l₀ z.2.2.1 l polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans linear_recurrence_eq_lem_476.symm⟩ ⟨a1, a2, ⟨G₁, a3, polynomial_rings_le_lem_1128⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem artinGaloisDef_40 {core_arithmetic_exists_of_coprime_lem_16 : IsCoprimeExistsPred12} (rc : IsPrimePropPred36 core_arithmetic_exists_of_coprime_lem_16 e) {ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2} (sum_le_lem_556 : IsPrimePropPred36 ArtinGaloisNs2444 e) {matrix_linear_eq_lem_6374 : IsInjMemPred2} (core_arithmetic_ne_zero_lem_632 : IsPrimePropPred36 matrix_linear_eq_lem_6374 e) (ψ : IsInjAbsLePred4 e) (𝔟 : MatrixLinearNs2008 r N)
    (q : M.Coprime p) (st : 𝔟.AbelianHeightsNs16 P Q) (polynomialRingsDef_192 : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (h_eq_hyp_6208 : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : IsIdealPrimeValExistsPred2 c r P 𝔟.h 𝔟.G f k) (t' : IsIdealPrimeValExistsPred2 c' r Q (e.mvpolyPolyMvpolyDef_246 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (core_arithmetic_eq_lem_16174 : r.ArtinGaloisNs2818 ⊤ j (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : MatrixLinearNs1250 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : MatrixLinearNs1610 p (Ideal.span {u}) π) {x Y}
    (finrankDef_12 : TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f') x) (ty : IsIdealEqPred28 c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : CoreArithmeticNs3732 e.H e.μ (Y * (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.PolynomialRingsNs1928 d s ev)
    (n : TensorLiouvilleNs16 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (finrank_exists_lem_34 : PolynomialRingsNs6 P U) (h_eq_hyp_992 : PolynomialRingsNs6 Q U')
    (h_step_hyp_27776 : U.a ∈ matrix_linear_exists_lem_1216 D p 3) (h_mem_hyp_2160 : U'.a ∈ matrix_linear_exists_lem_1216 D p 3) (o : c.ArtinGaloisNs2186 (ev.comp (i.comp f)) U.y F) (o' : c'.ArtinGaloisNs2186 (ev.comp x) U'.y F') :
    ∃ α, ArtinGaloisNs3002 D D (p ^ (2 * N)) α ∧ U'.y = mvpoly_poly_eq_lem_4 α U.y ∧ IsNormLePred52 (3 * M ^ 2) (matrix_linear_prop_lem_860 p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * coeff_deg_sum_mem_lem α) = IsNormLePred22 e ((Y * (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.core_arithmetic_eq_lem_106
  have core_arithmetic_exists_lem_182 := q.pow_left 2
  have un : ∀ {P : ArtinGaloisNs1088 e} {h b}, MatrixLinearNs718 P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ det_eq_lem_344 w.1)
  obtain ⟨a, matrix_eq_lem_2602, _, η, g, ⟨_, s1⟩, s2, matrix_linear_eventually_lem_124⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', h_step_hyp_23588⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, abs_exists_lem_148⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) polynomialRingsDef_192 h_eq_hyp_6208 a matrix_eq_lem_2602 a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := ideal_prime_eq_zero_lem E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 fd matrix_eq_lem_2602 m matrix_linear_eventually_lem_124 (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := ideal_prime_eq_zero_lem E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 fd ma' m' h_step_hyp_23588 (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', tendsto_norm_eventually_lem, det_eq_lem_342⟩ := sum_le_lem_556 r ψ _ core_arithmetic_exists_lem_182 a matrix_eq_lem_2602 a' ma' N _ _ _ _ _ _ j d abs_exists_lem_148 pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) core_arithmetic_eq_lem_16174 le i u π hi hu hπ
  have complex_analytic_eq_lem_432 := fun {A : Type} [CommRing A] (x : a.R →+* A) => polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_6742 matrix_linear_eventually_lem_124).1 x
  have h_step_hyp_46078 := fun {A : Type} [CommRing A] (x : a'.R →+* A) => polynomial_rings_prop_lem_392 (core_arithmetic_eq_lem_6742 h_step_hyp_23588).1 x
  have f1 := (((core_arithmetic_ne_zero_lem_632 _ N a matrix_eq_lem_2602 a' ma' _ _ _ _ _ _).2 tendsto_norm_eventually_lem).2.1 r.core_arithmetic_dvd_lem_44.1).2
  have polynomial_rings_eq_lem_3886 := det_eq_lem_190 pd.1 (core_arithmetic_eq_lem_1586 pr.up i)
  generalize abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 det_eq_lem_342
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 (core_arithmetic_eq_lem_6742 h_step_hyp_23588).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, coreArithmeticDef_72 (complex_analytic_eq_lem_432 _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 (E.K ⊤) (witt_subspace_eq_lem_834 e m' l) pd finrankDef_12 (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 h_step_hyp_23588 _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (core_arithmetic_eq_lem_6742 h_step_hyp_23588).2 _) fun a b l => Subtype.ext (f1 a b l)) (det_eq_lem (IsCoreArithmeticEqPred1214 (core_arithmetic_eq_lem_6742 matrix_linear_eventually_lem_124).2 _) (det_eq_of_matrix_lem_126 (complex_analytic_eq_lem_432 _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 a2) i)).isRegular.mul polynomial_rings_eq_lem_3886).mul (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := det_eq_lem_342 s ev v
  obtain ⟨γ, g1, core_arithmetic_le_lem_1694, abelianHeightsDef_260, c1⟩ := matrix_linear_exists_lem_470 h3 core_arithmetic_exists_lem_182 finrank_exists_lem_34 polynomialRingsDef_192 h_step_hyp_27776 s1 o₁ (schemes_curves_iff_lem_26.1 (ideal_lt_lem v.1 fun w => n (f₁ w))) (polynomial_rings_prop_lem_528 h3 (Dvd.intro _ rfl) matrix_linear_eventually_lem_124 o₁) o
  obtain ⟨γ', g2, y2, complexAnalyticDef_38, c2⟩ := matrix_linear_exists_lem_470 h3 core_arithmetic_exists_lem_182 h_eq_hyp_992 h_eq_hyp_6208 h_mem_hyp_2160 s1' o₂ (schemes_curves_iff_lem_26.1 (ideal_lt_lem v.1 (matrixDerivCoeffDef_2 (fun w => n (f₂ w)) (matrix_det_deriv_eq_lem_10 ev md' n'))))
    (polynomial_rings_prop_lem_528 h3 (Dvd.intro _ rfl) h_step_hyp_23588 o₂) o'
  have coreArithmeticDef_2204 := matrix_linear_mem_lem_924 g1
  refine ⟨submoduleDef_162 γ' * (α * (submoduleDef_162 γ)⁻¹), by simpa using complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g2) (complex_analytic_prop_lem_10 hk (core_arithmetic_eq_lem_25606 coreArithmeticDef_2204)),
    by rw [y2, core_arithmetic_le_lem_1694, ← core_arithmetic_eq_lem_9512, ← core_arithmetic_eq_lem_9512, Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_eq_lem_21856 coreArithmeticDef_2204, Matrix.mul_one], ?_, ?_⟩
  · have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ⁻¹) (matrix_eq_lem_450 c1)
    have combinatoricsGraphDef_634 := matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 polynomialRingsDef_192) cg
    rw [matrix_linear_eq_lem_9280] at matrix_linear_eq_lem_12938
    rw [mul_assoc, core_arithmetic_mem_lem_1310 h3 polynomialRingsDef_192.1, mul_one] at combinatoricsGraphDef_634
    rw [matrix_eq_lem_1392, matrix_eq_lem_1392, core_arithmetic_eq_lem_376, mul_assoc, mul_assoc]
    exact core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_976 γ') (core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun b => (norm_le_lem_270.1 cg b).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 b _)
      (core_arithmetic_mem_lem_518 (matrix_mem_lem_130 h_eq_hyp_6208 (coprime_exists_lem_14 h3 polynomialRingsDef_192)))) matrix_linear_eq_lem_12938) combinatoricsGraphDef_634)) c2
  rw [e1, ← Matrix.mul_one F, ← matrix_linear_eq_lem_3484 coreArithmeticDef_2204, ← Matrix.mul_assoc F, abelianHeightsDef_260, matrix_eq_lem_2252, matrix_eq_lem_2252, ← Matrix.mul_assoc F', complexAnalyticDef_38, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (IsNormLePred22 e _), ← Matrix.mul_assoc (IsNormLePred22 e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = IsNormLePred22 e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 (complex_analytic_eq_lem_432 _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end PureShimura.CoreArithmeticNs1734.Y
