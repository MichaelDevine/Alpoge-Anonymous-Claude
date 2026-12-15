import Proofs.CoreArithmetic.CoreArithmeticNs862ConvexMeasureSites

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : CombinatoricsGraphNs340 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure CoreArithmeticNs3124 : Prop extends ArtinGaloisNs452 u C where
  dt : PolynomialRingsNs280 E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  absDef_262 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ CoreArithmeticNs3660 E (coreArithmeticDef_26 m u) ∈ B
  matrix_linear_le_lem_368 : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ IsMatrixLinearExistsPred212 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e), ∀ y ∈ IsMatrixLinearExistsPred212 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e), x / y ∈ WittSubspaceNs282 C e
  two : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 = t
  matrix_linear_exists_of_matrix_lem_28 : ∀ x i j, i ≠ j → (C.S x).polynomial_rings_lt_lem_158 (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u → (C.S x).polynomial_rings_lt_lem_158 (u j) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u →
    (C.S x).polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E u θ i j) ≤ (C.S x).polynomial_rings_lt_lem_158 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring
  hH : ∀ x, CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158 → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).polynomial_rings_lt_lem_158 (sum_eq_lem_32 E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure WittSubspaceNs1102 (e : MatrixLinearRingNs4 C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : Place K v
  ht : IsPolynomialRingsIffPred48 (v z) = 1
  reg : MatrixLinearNs2330 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) v.valuationSubring
  hd : ∀ g, v (matrixDef_2 C e g) ≤ v g
  hm : IsPolynomialRingsIffPred48 (v (absSumAbsDef (coreArithmeticDef_26 m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ WittSubspaceNs282 C e, IsPolynomialRingsIffPred48 (W C e g) = IsPolynomialRingsIffPred48 (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : ConvexMeasureSitesNs2 u m v
  ord : nat_deg_exists_lem v u m = n
namespace CoreArithmeticNs3124
variable (h : CoreArithmeticNs3124 E u θ η C t)
include h
theorem core_arithmetic_mem_lem_262 (e : MatrixLinearRingNs4 C) (m : Fin 4) {x : F} (hx : x ∈ IsMatrixLinearExistsPred212 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e)) : x ∈ WittSubspaceNs282 C e := by
  simpa using h.tm e m x hx 1 (by simp [IsMatrixLinearExistsPred212])
theorem mvpoly_poly_eq_lem_10 {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : coreArithmeticDef_26 m θ i ∈ O ∧ coreArithmeticDef_26 m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.matrix_linear_le_lem_368 (coreArithmeticDef_26 m id i)
  rw [core_arithmetic_ne_lem_212 θ, core_arithmetic_ne_lem_212 η, e, e']
  exact ⟨a c, a c'⟩
theorem core_arithmetic_exists_lem_920 {e : MatrixLinearRingNs4 C} (a : ConvexMeasureSitesNs2 u m (W C e)) {v : Valuation F Γ} (b : IsCoreArithmeticExistsPred140 (C.S e.1) (C.q e.1 e.2) (WittSubspaceNs282 C e) e.2 v) :
    ∃ z n, WittSubspaceNs1102 E u θ η C m e v z n := by
  obtain ⟨mvpoly_poly_eq_lem_1986, ⟨z, polynomial_rings_eq_lem_4406⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := b
  have ok : ConvexMeasureSitesNs2 u m v := fun i hi => core_arithmetic_eq_lem_512 h.ne (fun i j => (core_arithmetic_le_lem_4402 _ (h.IsMvpolyPolyCoeffNeZeroPred e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((abs_iff_lem_166 mvpoly_poly_eq_lem_1986).1 (ok.matrixLinearDef_936 h.ne).1)
  have o : nat_deg_exists_lem v u m = n := by
    rw [← hn, LevelSeven.nat_deg_exists_lem, ← ok _ (core_arithmetic_ne_lem_72 (i := 3) (by decide)), ← combinatorics_graph_eq_lem_4784 (h.ne _) (h.ne _), ok.absSumAbsDef, core_arithmetic_eq_lem_7190, map_div₀,
      ok _ (core_arithmetic_ne_lem_72 (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ⟨h.dt.coreArithmeticDef_26 m, fun g hg => ?_, fun g hg => (polynomial_rings_exists_lem_690 g).1.trans hg,
    fun i hi => ⟨(ok.sum_eq_lem_26 h.ne hi).le, complex_analytic_prop_lem_94 (ok.sum_eq_lem_26 h.ne hi)⟩, h.mvpoly_poly_eq_lem_10 (val_mem_lem_46 mvpoly_poly_eq_lem_1986) m, by simpa using val_ne_zero_lem_66 mvpoly_poly_eq_lem_1986 7⟩,
    fun g => (polynomial_rings_exists_lem_690 g).1, hn, ?_, core_arithmetic_le_lem_4402, ok, o⟩
  · rw [hc]; exact val_mem_lem_78 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 c g hg
  · have := h.absDef_262 v mvpoly_poly_eq_lem_1986 ⟨z, polynomial_rings_eq_lem_4406⟩ m
    rw [o] at this
    omega
theorem fin {e : MatrixLinearRingNs4 C} (a : ConvexMeasureSitesNs2 u m (W C e)) {f : F} (hf : f ∈ WittSubspaceNs282 C e)
    (hR : ∀ R : Subalgebra K F, MatrixLinearNs2330 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (matrixDef_2 C e) R → absSumAbsDef (coreArithmeticDef_26 m u) 0 ∈ R ∧ (absSumAbsDef (coreArithmeticDef_26 m u) 0)⁻¹ ∈ R → (CoreArithmeticNs3660 E (coreArithmeticDef_26 m u))⁻¹ ∈ R → f ∈ R)
    (core_arithmetic_eq_lem_15176 : ∀ v z n, WittSubspaceNs1102 E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, absSumAbsDef (coreArithmeticDef_26 m u) i ∈ R ∧ (absSumAbsDef (coreArithmeticDef_26 m u) i)⁻¹ ∈ R := fun i => by
      rw [absSumAbsDef, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, core_arithmetic_ne_lem_212 u m i, core_arithmetic_ne_lem_212 u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.coreArithmeticDef_26 m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.mvpoly_poly_eq_lem_10 R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.core_arithmetic_exists_lem_920 a b
    rw [(c.tm f hf).1]; exact (abs_iff_lem_166 c.pl).1 (core_arithmetic_eq_lem_15176 v z n c)
theorem submoduleDef_184 (x : C.V) (n : ℕ) : (C.S x).polynomial_rings_lt_lem_158 (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : IsPolynomialRingsIffPred48 (t ^ n) = 0 := by rw [← h.submoduleDef_184 C.root, (C.S _).prop_fld_810]
theorem lin_indep_iff_of_mvpoly_poly_lem : t < 1 := (h.two C.root).symm.trans_lt ArtinGaloisNs780.norm_ne_zero_lem_56
theorem absDef_436 (e : MatrixLinearRingNs4 C) : W C e 2 = t := by
  have := core_arithmetic_lt_lem_44 _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem core_arithmetic_ne_zero_lem_632 {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) {i : Fin 4} (hi : i ≠ 0) : (C.S x).polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) i 3) ≤ (C.S x).polynomial_rings_lt_lem_158 2 := by
  rw [core_arithmetic_eq_lem_19032]; exact h.pp x _ _ (a _ (core_arithmetic_ne_lem_72 hi)) (a _ (core_arithmetic_ne_lem_72 (by decide)))
theorem core_arithmetic_prop_lem_930 {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) {y : F} (e : (C.S x).polynomial_rings_lt_lem_158 (absSumAbsDef (coreArithmeticDef_26 m u) 0) = (C.S x).polynomial_rings_lt_lem_158 (y ^ 28))
    (b : (C.S x).polynomial_rings_lt_lem_158 (y ^ 4 * absDef_14 E (coreArithmeticDef_26 m u)) ≤ (C.S x).polynomial_rings_lt_lem_158 2) : ArtinGaloisNs1088 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.S x).polynomial_rings_lt_lem_158 y :=
  ⟨h.dt.coreArithmeticDef_26 m, ArtinGaloisNs780.norm_ne_zero_lem_56, (pow_le_one_iff_of_nonneg (a := (C.S x).polynomial_rings_lt_lem_158 y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.matrixLinearDef_936 h.ne).1), e, a.sum_eq_lem_26 h.ne (by decide), a.sum_eq_lem_26 h.ne (by decide),
    fun i j c => by rw [core_arithmetic_ne_lem_212 θ m i, core_arithmetic_ne_lem_212 θ m j]; exact h.matrix_linear_exists_of_matrix_lem_28 x _ _ (core_arithmetic_ne_lem_228 m i j c), h.core_arithmetic_ne_zero_lem_632 a (by decide),
    h.core_arithmetic_ne_zero_lem_632 a (by decide), b⟩
theorem polynomial_rings_nonempty_lem {x : C.V} (a : CoreArithmeticNs1252 u (C.S x).polynomial_rings_lt_lem_158) (m : Fin 4) : ArtinGaloisNs1088 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.S x).polynomial_rings_lt_lem_158 1 :=
  h.core_arithmetic_prop_lem_930 (a.IsAnalyticLtPred m) (by rw [a.matrixLinearDef_936 h.ne, one_pow, map_one]) (by
    have b : (C.S x).polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) 0 3) ≤ (C.S x).polynomial_rings_lt_lem_158 2 := by rw [core_arithmetic_eq_lem_19032]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).polynomial_rings_lt_lem_158 (by linear_combination -(h.dt.coreArithmeticDef_26 m).core_arithmetic_eq_lem_1894)).trans_le ((C.S x).polynomial_rings_lt_lem_158.map_add_le
      ((C.S x).polynomial_rings_lt_lem_158.map_sub_le b (h.core_arithmetic_ne_zero_lem_632 (a.IsAnalyticLtPred m) (i := 1) (by decide))) (h.core_arithmetic_ne_zero_lem_632 (a.IsAnalyticLtPred m) (i := 2) (by decide))))
theorem core_arithmetic_eq_lem_166 (e : MatrixLinearRingNs4 C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).polynomial_rings_lt_lem_158 (mvpolyPolyIdealDef_138 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) i j) ≤ (C.S e.1).polynomial_rings_lt_lem_158 2) :
    W C e (coreArithmeticDef_730 E (coreArithmeticDef_26 m u) i j) = 1 := by
  have b := h.matrix_linear_exists_of_matrix_lem_28 e.1 _ _ (core_arithmetic_ne_lem_228 m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.matrix_linear_le_lem_368 (coreArithmeticDef_26 m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.matrix_linear_le_lem_368 (coreArithmeticDef_26 m id j)
  rw [mvpolyPolyIdealDef_138, core_arithmetic_ne_lem_212 θ m i, core_arithmetic_ne_lem_212 θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (sum_ne_zero_of_abs_lem _ e.2 ((a.trans_lt ArtinGaloisNs780.norm_ne_zero_lem_56).trans_eq b.symm)).trans ((core_arithmetic_lt_lem_44 _ _ _).trans b)
variable [CharZero F]
theorem absDef_12 : 0 < t := (matrix_linear_iff_lem_1166 (C.S C.root).polynomial_rings_lt_lem_158 two_ne_zero).trans_eq (h.two _)
theorem IsConvexMeasureExistsPred2 [IsAlgClosed K] {x : C.V} (a : ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158) : ∃ y, ArtinGaloisNs1088 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) (coreArithmeticDef_26 m η) (C.S x).polynomial_rings_lt_lem_158 y := by
  rcases ArtinGaloisNs452.core_arithmetic_exists_lem_108 a with b | b
  · exact ⟨1, h.polynomial_rings_nonempty_lem b m⟩
  obtain ⟨d⟩ := h.toArtinGaloisNs452.derivDef_6 x
  have k := matrix_linear_mem_lem_1976 _ d (h.tod 7) ((h.toArtinGaloisNs452.core_arithmetic_eq_lem_7108 m).le (fun _ => absSumAbsDef (coreArithmeticDef_26 m u) 0 * absDef_14 E (coreArithmeticDef_26 m u) ^ 7) (pow_pos h.absDef_12 7).ne' (h.tod 7)
    (fun e => h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun _ _ _ _ _ => statement_type_bridge) (fun e c _ => by
      have c' := h.toArtinGaloisNs452.subsetEqualIndicator c
      rw [map_mul, c'.matrixLinearDef_936 h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.polynomial_rings_nonempty_lem c' m).logSuppCoeffDef) 7)
    (fun e c => h.fin (h.core_arithmetic_le_lem_4224 e m c) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).1) fun v z n c => by
      have := core_arithmetic_le_of_val_lem c.pl c.ht c.reg.IsConvexMeasureEqPred148 (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922] at this
      exact (congrArg v (by rw [absDef_14]; ring)).trans_le this) ⟨x, d⟩ (b.deriv_norm_integral_le_lem_2 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (absSumAbsDef (coreArithmeticDef_26 m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.core_arithmetic_prop_lem_930 a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).polynomial_rings_lt_lem_158 (by ring)).trans_le k
omit h in
theorem core_arithmetic_ne_zero_lem_98 {e : MatrixLinearRingNs4 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : WittSubspaceNs1102 E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, e1⟩ := c.reg.IsAbsPropPred2
  have := lead (X := MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ)) c.pl c.ht c.reg.IsConvexMeasureEqPred148 (c.reg.toPolynomialRingsNs280.matrixLinearDef_936 0) c.hm (c.reg.all 1 (by decide)).1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    (by rwa [c.reg.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922]) c.or
  rw [map_mul, coreArithmeticDef_610, map_div₀, map_mul, map_pow, c.ok.sum_eq_lem_26 hu (i := 1) (by decide), c.ok.sum_eq_lem_26 hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem val_mem_lem_82 {e : MatrixLinearRingNs4 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : WittSubspaceNs1102 E u θ η C m e v z n) (a : CoreArithmeticNs1252 u (W C e)) :
    absSumAbsDef (coreArithmeticDef_26 m u) 0 ∈ v.valuationSubring ∧ (absSumAbsDef (coreArithmeticDef_26 m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := CoreArithmeticNs1252.matrixLinearDef_936 (w := v) (fun i => core_arithmetic_eq_lem_512 h.ne (fun i j => (c.tm _ (h.IsMvpolyPolyCoeffNeZeroPred e i j)).2) (a i)) h.ne m
  ⟨b.le, complex_analytic_prop_lem_94 b⟩
theorem convexMeasureDef_712 : ((∀ e m, CoreArithmeticNs3798 u m (W C e) → W C e (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, ConvexMeasureSitesNs2 u m (C.S x).polynomial_rings_lt_lem_158 → (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, CoreArithmeticNs3798 u m (W C e) → ∀ v z n, WittSubspaceNs1102 E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.toArtinGaloisNs452.abs_exists_lem_108 (fun m => coreArithmeticDef_610 (coreArithmeticDef_26 m u) * MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) ^ 4) (coreArithmeticDef_610 (coreArithmeticDef_26 0 u) * coreArithmeticDef_378 E (coreArithmeticDef_26 0 u) ^ 4) (pow_pos h.absDef_12 12).ne' (h.tod 12)
    (fun e m => ⟨h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212]), h.core_arithmetic_mem_lem_262 e 0 (by simp [IsMatrixLinearExistsPred212])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.core_arithmetic_le_lem_4224 e m c) (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212])) (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.2.1)
      fun v z n c => (core_arithmetic_ne_zero_lem_98 c h.ne).1)
    fun e c => h.fin (c.IsAnalyticLtPred 0) (h.core_arithmetic_mem_lem_262 e 0 (by simp [IsMatrixLinearExistsPred212])) (fun R r g _ => (r.ncard_supp_eq_zero_of_lin_indep_lem g).2.1)
      fun v z n k => (k.reg.ncard_supp_eq_zero_of_lin_indep_lem (h.val_mem_lem_82 k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.polynomial_rings_nonempty_lem a m
    obtain ⟨s, hs, sum_eq_lem_1098⟩ := prime_exists_lem_40 p.tensorLiouvilleDef_20
    have := p.val_mem_lem_44; have := complex_analytic_prop_lem_94 p.g2
    have : coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3 ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring := p.polynomial_rings_le_lem_12.le
    have : absSumAbsDef (coreArithmeticDef_26 m u) 0 ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring := (a.matrixLinearDef_936 h.ne m).le
    have : absSumAbsDef (coreArithmeticDef_26 m u) 1 ∈ (C.S x).polynomial_rings_lt_lem_158.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at sum_eq_lem_1098
    have k : (C.S x).polynomial_rings_lt_lem_158 (coreArithmeticDef_610 (coreArithmeticDef_26 m u) * (MatrixLinearNs332 E (coreArithmeticDef_26 m u) (coreArithmeticDef_26 m θ) - coreArithmeticDef_378 E (coreArithmeticDef_26 m u)) ^ 4) ≤ t ^ 12 := (core_arithmetic_le_lem_5160
      (r := absSumAbsDef (coreArithmeticDef_26 m u) 0 * absSumAbsDef (coreArithmeticDef_26 m u) 1 * (absSumAbsDef (coreArithmeticDef_26 m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * coreArithmeticDef_730 E (coreArithmeticDef_26 m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [MatrixLinearNs332, sum_eq_lem_1098, coreArithmeticDef_610]; ring)).trans_eq (h.submoduleDef_184 x 12)
    rw [h.dt.core_arithmetic_eq_lem_4492 0, ← h.dt.core_arithmetic_eq_lem_4492 m] at b ⊢
    refine core_arithmetic_lt_lem_690 _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt (core_arithmetic_lt_lem_690 _ ?_)).symm) id))
    exact ((congrArg (C.S x).polynomial_rings_lt_lem_158 (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (core_arithmetic_ne_zero_lem_98 c h.ne).2 n0
      (core_arithmetic_iff_lem_882 c.pl (a e m b).1 ((c.tm _ (h.core_arithmetic_mem_lem_262 e m (by simp [IsMatrixLinearExistsPred212]))).1.symm.trans (a e m b).2))
end CoreArithmeticNs3124

end Arithmetic2.CoreArithmeticNs862
