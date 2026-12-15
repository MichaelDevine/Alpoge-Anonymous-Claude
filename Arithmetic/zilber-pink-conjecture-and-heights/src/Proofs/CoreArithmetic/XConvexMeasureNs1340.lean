import Proofs.CoreArithmetic.XCoreArithmeticEqPart6

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N}
  {P P' Q Q' Q₁ Q₂ : ArtinGaloisNs1088 e} {γ : matrixLinearDef_768 D.n}
variable (𝔞) in
structure ConvexMeasureNs1340 (i : MatrixLinearNs1250 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) : Prop where
  hi : (r.A d).subtype.comp i = r.ι
  pd : MatrixLinearNs1610 p I π
  ex : ∃ t ev, r.PolynomialRingsNs1928 d t ev
  sep : ∀ y : r.A d, (∀ t ev, r.PolynomialRingsNs1928 d t ev → ev y = 0) → y = 0
  ev : ∀ t ev, r.PolynomialRingsNs1928 d t ev → ev π ∈ maximalIdeal _ ∧ ev.comp (i.comp C) = e.ι ∧ TensorLiouvilleNs16 (maximalIdeal _) (e.ι.comp constantCoeff) (ev.comp i)
  ArtinGaloisNs2444 : ∀ L : ℕ, L.Coprime p → ∀ a ∈ e.𝒜 (3 * L), ∀ a' ∈ e.𝒜 (3 * L), ∀ κ f f' k k' G G',
    IsCoreArithmeticEqPred2976 a a' r N κ f f' (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k) → IsIdealExistsPred74 a r.φ₁ G f k → IsIdealExistsPred74 a' r.φ₁ G' f' k' →
    ∃ x' Y, TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f') x' ∧ IsIdealEqPred28 a' I (i.comp f') x' Y ∧ ArtinGaloisNs2456 e N a a' κ (r.ι.comp C) (r.ι.comp f)
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map (r.A d).subtype) ∧ ∀ t ev, r.PolynomialRingsNs1928 d t ev →
      ∃ α y, CoreArithmeticNs1322 e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * abelianHeightsDef_598 r.φ₁ 𝔞.G 𝔞.Γ N * k).map i).map ev)
variable (e) in
structure CoreArithmeticNs1742 : Prop extends CoreArithmeticNs2114 e where
  mvpolyPolyIdealDef_138 : IsInjAbsLePred4 e
  abs_lt_lem_178 : IsCoreArithmeticMemPred60 (rfl : IsCoreArithmeticMemPred56 = PolynomialRingsNs1928 _) e
  matrix_linear_exists_lem_470 : ∀ r N (𝔞 : MatrixLinearNs2008 (e := e) r N), ∃ d i I π, ConvexMeasureNs1340 (d := d) 𝔞 i I π
theorem core_arithmetic_eq_lem_17826 (k : PolynomialRingsNs1928 CoreArithmeticNs2114) (abs_lt_lem_178 : IsCoreArithmeticMemPred56) (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred2) (den : IsCoreArithmeticExistsPred418) : PolynomialRingsNs1928 fun e => IsInjAbsLePred4 e → CoreArithmeticNs1742 e :=
  (k.core_arithmetic_eq_lem_264 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 abs_lt_lem_178 ((matrix_linear_exists_of_prime_lem_20 ArtinGaloisNs2444).core_arithmetic_eq_lem_264 ((zmodDef_250 witt_subspace_eq_lem_1904).core_arithmetic_eq_lem_264 (zmodDef_250 (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, ArtinGaloisNs2444⟩, ⟨_, witt_subspace_eq_lem_1904⟩, _, den⟩ mvpolyPolyIdealDef_138 => ⟨κ, mvpolyPolyIdealDef_138, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, witt_subspace_eq_lem_1904⟩ := witt_subspace_eq_lem_1904 r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := witt_subspace_eq_lem_1904 (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast combinatorics_graph_prop_lem_2.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => ArtinGaloisNs2444 r mvpolyPolyIdealDef_138 L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.tac_step_4 κ.pS).core_arithmetic_eq_lem_3572 (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.matrixDetDef_36 t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => combinatorics_graph_prop_lem_2.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.tensorPower.2.2.symm)).trans (matrix_linear_lt_lem_352 (r.tensorPower.2.2 ▸ mem _ _))
    refine ⟨(IsMatrixLinearLePred76 _ _).2 ?_, RingHom.ext fun c => matrix_linear_le_lem_2088 c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.tensorPower.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := core_arithmetic_eq_zero_lem_944 s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (matrix_linear_le_lem_2088 _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (IsMatrixLinearLePred76 _ _).2 t1 : ev _ ∈ _)⟩
theorem core_arithmetic_mem_lem_1208 {j α κ} (h : ArtinGaloisNs3002 D D (p ^ j) α) (c : IsNormLePred52 (3 * L) (matrix_linear_prop_lem_860 p α) κ) (m : κ ∈ matrix_linear_exists_lem_1216 D p 3) : matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 :=
  coprime_lt_lem_4 h (polynomial_rings_prop_of_abs_lem_30 three_pos (norm_le_lem_270.2 fun q => convex_measure_eq_lem_3208 (p := p) (n := D.n) ▸
    ((norm_le_lem_270.1 c q).mono (ideal_dvd_lem_2 q (dvd_mul_right 3 L))).trans (norm_le_lem_270.1 m.2.1 q)))
theorem triv : P.y = mvpoly_poly_eq_lem_4 1 P.y ∧ P.a = matrix_linear_prop_lem_860 p 1 * P.a ∧ P.E * coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 D.n ℚ) = P.E :=
  ⟨(matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208, one_mul], by rw [matrix_mem_lem_142, Matrix.mul_one]⟩
theorem core_arithmetic_eq_lem_21584 : P.y = mvpoly_poly_eq_lem_4 1 P.y ∧ P.a = matrix_linear_prop_lem_860 p 1 * P.a * 1 ∧ P.E * coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 D.n ℚ) = P.E := ⟨triv.1, triv.2.1.trans (mul_one _).symm, triv.2.2⟩
theorem core_arithmetic_eq_lem_12256 {R : Type} [CommRing R] {x x' : R →+* e.W} (h : e.ι.comp x = e.ι.comp x') : x = x' :=
  RingHom.ext fun r => inj_eq_lem_352 _ (DFunLike.congr_fun h r)
theorem core_arithmetic_eq_lem_7456 (h : 𝔞.ArtinGaloisNs1958 M P Q) (u : Eq P P') (v : Eq Q Q') : 𝔞.ArtinGaloisNs1958 M P' Q' :=
  let ⟨_, _, a, a', x, x', s, t, w⟩ := h; ⟨_, _, a, a', x, x', schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 u) s, schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 v) t, w⟩
theorem core_arithmetic_eq_lem_14036 (h : 𝔞.ArtinGaloisNs1958 M P Q) : Q.ConvexMeasureSitesNs2 :=
  let ⟨_, _, _, _, _, _, _, t, w⟩ := h; core_arithmetic_iff_lem_1066 (schemes_curves_eq_lem_1018 t) ⟨(core_arithmetic_exists_lem_1228 w).2.elim fun _ => polynomial_rings_eq_of_inj_lem_26, w.2.2.2.1.1⟩
variable {a a' b a₁ a₂ : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
theorem polynomial_rings_iff_lem_290 (cp : L.Coprime p) (ha : a ∈ e.𝒜 _) (hb : b ∈ e.𝒜 _) (u : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {y z z' E E'} (o : a.ArtinGaloisNs2186 z y E)
    (o' : b.ArtinGaloisNs2186 z' (mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y) E') : ∃ c ∈ e.𝒜 (3 * L), ∃ c' ∈ e.𝒜 (3 * L), ∃ η g η₂ g₂ η₁ g₁ w E, Over c a η g 1 ∧
      Over c c' η₂ g₂ 1 ∧ Over c' b η₁ g₁ (submoduleDef_162 γ) ∧ c.ArtinGaloisNs2186 w y E ∧ w.comp η = z ∧ (w.comp η₂).comp η₁ = z' := by
  obtain ⟨c', h', w', η₁, g₁, E₁, o₁, rfl, v₁⟩ := matrix_linear_exists_of_coprime_lem_4 (L := 3 * L) hb (by ring) cp (Nat.coprime_one_left p) (matrix_linear_mem_lem_924 u) (matrix_linear_mem_lem_128 o) o'
  obtain ⟨c, h, η, η₂, g, g₂, w, v, v₂, rfl, rfl, E₂, o₂⟩ := e.val_fld_2590.meet _ a ha c' h' _ _ _ _ _ o o₁
  exact ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, E₂, v, v₂, v₁, o₂, rfl, rfl⟩
variable (a Q x 𝔞) in
def IsDiffOnDiffNormMemPred (i : MatrixLinearNs1250 1 e.W →+* r.A d) (I : Ideal (r.A d)) (π : r.A d) (f : a.R →+* MatrixLinearNs1250 1 e.W) (k : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) (z : a.R →+* r.A d)
    (Y : CoreArithmeticNs1920 e.s.N (r.A d)) : Prop := constantCoeff.comp f = x ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ k ∧ CoreArithmeticNs3732 e.H e.μ k ∧
  IsSubmoduleLtPred2 a Q x (e.mvpolyPolyMvpolyDef_246 𝔞.b N 𝔞.h') (k.map constantCoeff) ∧ TensorLiouvilleNs16 (Ideal.span {π}) (i.comp f) z ∧ IsIdealEqPred28 a I (i.comp f) z Y
theorem ConvexMeasureNs1340.norm_sum_eq_lem_28 {i I π} (R : ConvexMeasureNs1340 (d := d) 𝔞 i I π) {f k z Y} (h : IsDiffOnDiffNormMemPred 𝔞 Q a x i I π f k z Y) {t ev} (v : r.PolynomialRingsNs1928 d t ev) :
    TensorLiouvilleNs16 (maximalIdeal _) (e.ι.comp x) (ev.comp z) :=
  h.1 ▸ matrixDerivCoeffDef_2 (ideal_le_lem_84 (R.ev t ev v).2.2 f) (matrix_det_deriv_eq_lem_10 h.2.2.2.2.1 ev (ideal_le_lem_20 _ (R.ev t ev v).1))
namespace CoreArithmeticNs1742
variable (κ : CoreArithmeticNs1742 e) (cp : L.Coprime p)
include κ
theorem core_arithmetic_prop_lem_2902 (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : ArtinGaloisNs3002 D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3)
    (v : Q'.y = mvpoly_poly_eq_lem_4 α Q.y ∧ Q'.a = matrix_linear_prop_lem_860 p α * Q.a ∧ Q'.E * coeff_deg_sum_mem_lem α = Q.E) : 𝔞.CoreArithmeticNs24 a b x (x'.comp η) P Q' :=
  κ.core_arithmetic_prop_of_coprime_lem_4 (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) complex_analytic_ne_zero_lem_18 h matrix_linear_eq_zero_lem_552 o s.2.2.1 m core_arithmetic_eq_lem_21584
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem core_arithmetic_prop_lem_3286 (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : ArtinGaloisNs3002 D D 1 α) (o : Over a b η g α) (m : P'.a ∈ matrix_linear_exists_lem_1216 D p 3)
    (v : P'.y = mvpoly_poly_eq_lem_4 α P.y ∧ P'.a = matrix_linear_prop_lem_860 p α * P.a ∧ P'.E * coeff_deg_sum_mem_lem α = P.E) : 𝔞.CoreArithmeticNs24 b a' (x.comp η) x' P' Q :=
  κ.core_arithmetic_prop_of_coprime_lem_4 (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h complex_analytic_ne_zero_lem_18 o matrix_linear_eq_zero_lem_552 m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ core_arithmetic_eq_lem_21584
theorem core_arithmetic_eq_lem_20002 (ha : a ∈ e.𝒜 _) {f k f' k'} (T : IsIdealPrimeValExistsPred2 a r P 𝔞.h 𝔞.G f k) (T' : IsIdealPrimeValExistsPred2 a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.monoAbsDef ha (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).1.wn.1 (matrix_linear_prop_lem_2404 F constantCoeff (core_arithmetic_eq_lem_21494 r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.convexMeasureDef_680 (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (matrix_linear_eq_of_ideal_lem o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem core_arithmetic_exists_lem_32 (s : 𝔞.CoreArithmeticNs24 a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.ArtinGaloisNs2186 z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.CoreArithmeticNs24 a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := schemes_curves_prop_lem_1308 κ.core_arithmetic_eq_lem_106 t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (core_arithmetic_exists_lem_1228 s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := polynomial_rings_iff_lem_290 cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.matrix_linear_exists_lem_774 h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := core_arithmetic_eq_lem_12256 q
  exact ⟨_, rfl, κ.core_arithmetic_prop_lem_2902 (κ.core_arithmetic_prop_lem_2902 (κ.core_arithmetic_prop_of_coprime_lem κ.abs_lt_lem_178 cp h v₀ o₂ s) h' complex_analytic_ne_zero_lem_18 v₂ s.2.2.2.1 triv) hb (matrix_linear_mem_lem_924 u) v₁ m v⟩
theorem pre (s₁ : 𝔞.CoreArithmeticNs24 a a₁ x x₁ P Q₁) (s₂ : 𝔞.CoreArithmeticNs24 a a₂ x x₂ P Q₂) {i I π} (R : ConvexMeasureNs1340 (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    IsDiffOnDiffNormMemPred 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ IsDiffOnDiffNormMemPred 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.PolynomialRingsNs1928 d t ev → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
      IsNormLePred52 (3 * L) (matrix_linear_prop_lem_860 p (submoduleDef_162 γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.ArtinGaloisNs2186 (ev.comp z₁) y E ∧ a₂.ArtinGaloisNs2186 (ev.comp z₂) (mvpoly_poly_eq_lem_4 (submoduleDef_162 γ) y) E' ∧
        E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, matrix_linear_mem_lem_2048, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.core_arithmetic_eq_lem_20002 ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.ArtinGaloisNs2444 L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.ArtinGaloisNs2444 L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := matrix_linear_iff_lem_1092.1 F₁
  obtain ⟨A₂, B₂, -⟩ := matrix_linear_iff_lem_1092.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.core_arithmetic_exists_lem_1284 ha T.1 hs
  have U₁ := linear_recurrence_eq_lem_954 (κ.core_arithmetic_dvd_lem_104 h₁ R.pd n₁ t₁).1 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A₁) i)
  have U₂ := linear_recurrence_eq_lem_954 (κ.core_arithmetic_dvd_lem_104 h₂ R.pd n₂ t₂).1 (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A₂) i)
  have val_fld_2604 := coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 matrix_linear_mem_lem_2048
  have ψ := κ.mvpolyPolyIdealDef_138.threeSiteGhzOrWittVar L cp a ha _ _ _ (core_arithmetic_dvd_lem_44 r) N _ _ a₁ h₁ a₂ h₂ _ (matrix_mem_lem_130 m₁ val_fld_2604) _ (matrix_mem_lem_130 m₂ val_fld_2604) _ _ _ _ fr u
    (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_954 U₂ (linear_recurrence_eq_lem_872 U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, core_arithmetic_mem_lem_406 κ.core_arithmetic_eq_lem_106 val_fld_2604.1, mul_one, ← R.hi] at ψ
  have := mvpoly_poly_eq_lem_1232 ev (polynomial_rings_prop_of_inj_lem_6 (j := i.comp C) (r.A d).subtype Subtype.val_injective (polynomial_rings_eq_lem_5472 r.core_arithmetic_dvd_lem_44.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.mvpolyPolyIdealDef_138.tac_step_34 L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := artin_galois_le_lem_2804 h (Nat.coprime_one_left p) three_pos (matrix_linear_eq_lem_12938 κ.core_arithmetic_eq_lem_106) (core_arithmetic_mem_lem_1208 h c (matrix_mem_lem_130 m₂ (coprime_exists_lem_14 κ.core_arithmetic_eq_lem_106 m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem core_arithmetic_exists_of_ideal_lem {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.CoreArithmeticNs24 a a' x x₁ P Q₁) (s₂ : 𝔞.CoreArithmeticNs24 a a' x x₂ P Q₂)
    (m : TensorLiouvilleNs16 (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : IsNormLePred52 (3 * L) Q₁.a Q₂.a) : ∃ k ∈ matrix_linear_exists_lem_1216 D p (3 * L), Eq Q₁ (Q₂.core_arithmetic_eq_lem_134 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.matrix_linear_exists_lem_470 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.PolynomialRingsNs1928 d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := artin_galois_le_lem_2804 (matrix_linear_mem_lem_924 u) (Nat.coprime_one_left p) (artin_galois_eq_lem_4242 ((matrix_linear_eq_lem_12938 κ.core_arithmetic_eq_lem_106).mul_left cp)) ((matrix_linear_eq_lem_12938 κ.core_arithmetic_eq_lem_106).mul_left cp)
      ⟨(matrix_linear_mem_lem_112 u).1, norm_le_lem_270.2 fun l => (norm_le_lem_270.1 q l).trans (core_arithmetic_mem_lem_406 κ.core_arithmetic_eq_lem_106 m₁.1 ▸ (norm_le_lem_270.1 c l).symm.matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _))
        (norm_nonneg _) (core_arithmetic_mem_lem_518 m₂) (core_arithmetic_iff_lem_468.1 m₁.2.2 l)), (matrix_linear_mem_lem_112 u).2.2⟩
    rw [s] at o' w
    have o' := ideal_matrix_val_iff_lem u' o'
    have z := statement_type_bridge o o' (matrixDerivCoeffDef_2 (witt_subspace_eq_lem_3536 (R.norm_sum_eq_lem_28 H₁ v)) (matrixDerivCoeffDef_2 m (R.norm_sum_eq_lem_28 H₂ v)))
    rw [← z] at o'
    rw [matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((matrix_linear_eq_of_ideal_lem o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := matrixDerivCoeffDef_2 n₁ (witt_subspace_eq_lem_3536 n₂)
  obtain ⟨Y, t⟩ := κ.core_arithmetic_exists_lem_932 ha R.pd n
  obtain rfl := κ.matrix_linear_eq_lem_12324 ha R.pd n₁ (κ.matrix_linear_eq_of_ideal_lem_24 ha R.pd n t n₂ t₂) t₁
  have u₁ := polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.core_arithmetic_dvd_lem_104 ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (κ.core_arithmetic_dvd_lem_104 ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.core_arithmetic_eq_lem_5498 ha R.pd n t (linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 (det_eq_lem B₁ (det_eq_of_matrix_lem_126 A₁)) i) (det_eq_of_matrix_lem_126 u₁).isRegular (g ▸ IsCoreArithmeticEqPred1214 (det_eq_lem B₂ (det_eq_of_matrix_lem_126 A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.inj_exists_lem_48 r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (det_eq_of_matrix_lem_126 A₂)
  obtain ⟨γ, u, y, w⟩ := (ideal_iff_lem_104 o₁).1 o₂
  have coreArithmeticDef_2204 := matrix_mem_lem_130 (matrix_linear_mem_lem_112 (p := p) (core_arithmetic_le_lem_6248 (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (matrix_linear_iff_lem_722 κ.core_arithmetic_eq_lem_106 coreArithmeticDef_2204 m₂).1 (norm_le_lem_270.2 fun l => one_mul Q₂.a ▸ (norm_le_lem_270.1 (matrix_linear_mem_lem_112 u).2.1 l).matrix_det_eq_zero_lem_2 (norm_le_lem_270.1 c l) (norm_nonneg _)
    (core_arithmetic_mem_lem_976 _) (core_arithmetic_mem_lem_518 m₂)), matrix_linear_eq_lem_358 u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [core_arithmetic_mem_lem_406 κ.core_arithmetic_eq_lem_106 m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem core_arithmetic_exists_lem_616 (s₁ : 𝔞.CoreArithmeticNs24 a a₁ x x₁ P Q₁) (s₂ : 𝔞.CoreArithmeticNs24 a a₂ x x₂ P Q₂) : ∃ k ∈ matrix_linear_exists_lem_1216 D p (3 * L), Eq Q₁ (Q₂.core_arithmetic_eq_lem_134 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.matrix_linear_exists_lem_470 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (core_arithmetic_exists_lem_1228 s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := matrix_linear_eq_lem_10600 o' (matrix_linear_eq_lem_13726 ((e.prod_mem_of_submodule_lem_12.tower L 0 cp).2.2 1 c1 _ _ _ (matrix_linear_mem_lem_924 u) (by
    rw [one_pow, mul_one]; exact coprime_exists_of_ideal_lem o₁ o (R.norm_sum_eq_lem_28 H₁ v))))
  have t := core_arithmetic_iff_lem_804 (P := Q₁) (matrix_linear_mem_lem_924 u) c1
  obtain ⟨z, rfl, s⟩ := κ.core_arithmetic_exists_lem_32 cp s₁ t (matrix_mem_lem_130 (matrix_linear_mem_lem_112 u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.core_arithmetic_exists_of_ideal_lem cp s s₂ (matrixDerivCoeffDef_2 n (witt_subspace_eq_lem_3536 (R.norm_sum_eq_lem_28 H₂ v))) (norm_le_lem_270.2 fun l => by
    have := (norm_le_lem_270.1 q l).matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_mem_lem_976 _) (core_arithmetic_mem_lem_518 m₁)
    rwa [mul_assoc, core_arithmetic_mem_lem_1310 κ.core_arithmetic_eq_lem_106 m₁.1, mul_one] at this)
  exact ⟨k, m, schemes_curves_eq_lem_24 t g⟩
omit cp
theorem core_arithmetic_exists_of_coprime_lem_16 (exs : IsCoreArithmeticMemPred60 (rfl : IsPolynomialRingsExistsPred184 = PolynomialRingsNs1928 _) e) (c : M.Coprime p) (f : MatrixLinearNs718 P 𝔞.h 𝔞.b) (h : 𝔞.ArtinGaloisNs1958 M P Q) (m : P.a ∈ matrix_linear_exists_lem_1216 D p 3)
    (m' : Q.a ∈ matrix_linear_exists_lem_1216 D p 3) {a a' : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.ArtinGaloisNs2186 x P.y E)
    (o' : a'.ArtinGaloisNs2186 x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.CoreArithmeticNs24 a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := schemes_curves_prop_lem_1308 κ.core_arithmetic_eq_lem_106 u m s.2.2.1
  obtain ⟨_, o₁⟩ := (core_arithmetic_exists_lem_1228 s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := polynomial_rings_iff_lem_290 cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.core_arithmetic_exists_of_coprime_lem_6 f (κ.IsMvpolyPolyIdealExistsPred70 r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := core_arithmetic_eq_lem_12256 q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.mvpolyPolyIdealDef_138 N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.core_arithmetic_exists_lem_616 cp s (κ.core_arithmetic_prop_lem_3286 (κ.core_arithmetic_prop_lem_3286 s₂ h' complex_analytic_ne_zero_lem_18 v₂ m triv) s.1 (matrix_linear_mem_lem_924 g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.core_arithmetic_exists_lem_32 cp (κ.core_arithmetic_eq_lem_10746 (κ.core_arithmetic_prop_lem_3286 s₂ ha complex_analytic_ne_zero_lem_18 v₀ m triv) mk) (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_24 v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end CoreArithmeticNs1742
theorem core_arithmetic_exists_lem_616 (k : PolynomialRingsNs1928 fun e => IsInjAbsLePred4 e → CoreArithmeticNs1742 e) : IsCoprimeEqPred2 := k.mono fun _ κ _ mvpolyPolyIdealDef_138 _ _ _ _ _ _ _ _ _ _ _ _ cp => (κ mvpolyPolyIdealDef_138).core_arithmetic_exists_lem_616 cp
theorem core_arithmetic_exists_of_coprime_lem_16 (k : PolynomialRingsNs1928 fun e => IsInjAbsLePred4 e → CoreArithmeticNs1742 e) (exs : IsPolynomialRingsExistsPred184) : IsCoprimeExistsPred12 := (k.core_arithmetic_eq_lem_264 exs).mono
  fun _ ⟨κ, u⟩ _ mvpolyPolyIdealDef_138 _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ mvpolyPolyIdealDef_138).core_arithmetic_exists_of_coprime_lem_16 u c f h m m' ha ha'

end PureShimura.CoreArithmeticNs1734.X
