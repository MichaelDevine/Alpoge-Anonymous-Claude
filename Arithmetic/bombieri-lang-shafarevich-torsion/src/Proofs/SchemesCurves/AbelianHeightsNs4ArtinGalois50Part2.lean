import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522PolynomialRingsMvpoly

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 CategoryTheory AlgebraicGeometry PolynomialRingsNs1366

namespace SchemesCurvesNs230

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))} (Z : AbelianHeightsBoundsNs2 c u k)

def artinGaloisDef_50 (c : WittSubspaceNs1084 A.X (Fin m)) : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem schemes_curves_exists_lem_252 (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.mvpolyPolyDef_1202 a
  exact ⟨j, hj.ne_zero⟩

theorem schemes_curves_ne_zero_lem_88 {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.ConvexMeasureNs1152 σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (artinGaloisDef_50 c).ArtinGaloisNs1958 (specMap (σ : ℂ →+* ℂ) ≫ (Z.cover x).artinGaloisDef_16) fun i => σ (Z.form i x) :=
    PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map (artinGaloisDef_50 c) (σ : ℂ →+* ℂ) (Z.mvpolyPolyDef_1202 x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) (Z.mvpolyPolyDef_1202 x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem schemes_curves_prop_lem_1146 {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.ConvexMeasureNs1152 σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := ArtinGaloisNs1088.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).artinGaloisDef_16 := rfl
  have h₁ : (artinGaloisDef_50 c).ArtinGaloisNs1958 Q.artinGaloisDef_16 fun i => σ.1 (Z.form i x) :=
    hQ ▸ PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map (artinGaloisDef_50 c) (σ.1 : ℂ →+* ℂ) (Z.mvpolyPolyDef_1202 x)
  have h₂ : (artinGaloisDef_50 c).ArtinGaloisNs1958 Q.artinGaloisDef_16 (Z.form · x') :=
    (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.ext (artinGaloisDef_50 c) h₂ (Z.mvpolyPolyDef_1202 x')
  show (Z.cover x').artinGaloisDef_16 = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem matrix_eq_lem_786 (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem schemes_curves_prop_of_matrix_lem_10 {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω d F) (hG : ComplexAnalyticNs154 Ω d' G) :
    ComplexAnalyticNs154 Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem schemes_curves_eq_of_matrix_lem_10 {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω d F) :
    ComplexAnalyticNs154 Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : artinGaloisDef_132 (-x) = -artinGaloisDef_132 x := funext fun i => by simp [artinGaloisDef_132]
  have hp (a : V (Fin g)) : convex_measure_exists_lem_240 Ω (-a) = -convex_measure_exists_lem_240 Ω a := by simp [convex_measure_exists_lem_240, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem schemes_curves_eq_lem_3878 (i : Fin 4 → Fin m) : ComplexAnalyticNs154 Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.artin_galois_prop_lem_18 i) := by
  have h := schemes_curves_prop_of_matrix_lem_10 (schemes_curves_prop_of_matrix_lem_10 (Z.coreArithmeticDef_1122 (i 0)) (schemes_curves_eq_of_matrix_lem_10 (Z.coreArithmeticDef_1122 (i 1))))
    (schemes_curves_prop_of_matrix_lem_10 (Z.coreArithmeticDef_1122 (i 2)) (schemes_curves_eq_of_matrix_lem_10 (Z.coreArithmeticDef_1122 (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem schemes_curves_eq_lem_2640 {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    mvpoly_poly_eq_lem_4 ((2 ^ 2 : ℕ) : ℝ) b (Z.artin_galois_prop_lem_18 i) = Z.artin_galois_prop_lem_18 i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [mvpoly_poly_eq_lem_4] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := schemes_curves_exists_lem_252 Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [mvpoly_poly_eq_lem_4, AbelianHeightsBoundsNs2.artin_galois_prop_lem_18]
  rw [matrix_eq_lem_786]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem core_arithmetic_eq_lem_16162 {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (hX : Z.MatrixLinearNs1238 X) (i : Fin 4 → Fin m) :
    MatrixLinearNs1424 X.Ω X.lattice (2 ^ 2) (Z.artin_galois_prop_lem_18 i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast schemes_curves_eq_lem_3878 Z i, fun l hl => ?_⟩
  have : linear_recurrence_eq_of_computable_lem l ∈ X.matrixMatrixDef_12 := (PolynomialRingsNs1366.matrix_iff_lem_8 (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast schemes_curves_eq_lem_2640 Z ((hX.periods _).1 this) i

theorem schemes_curves_exists_lem_194 (a : V (Fin g)) : ∃ i, Z.artin_galois_prop_lem_18 i a ≠ 0 := by
  obtain ⟨j, hj⟩ := schemes_curves_exists_lem_252 Z a
  obtain ⟨j', hj'⟩ := schemes_curves_exists_lem_252 Z (-a)
  exact ⟨![j, j', j, j'], by simp [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, hj, hj']⟩

theorem schemes_curves_ne_zero_lem_28 {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (inf_place_fld_8 : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, prop_fld_236⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero inf_place_fld_8 (mul_ne_zero (mul_ne_zero hi₀ prop_fld_236) (mul_ne_zero hi₀ prop_fld_236)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero inf_place_fld_8 (mul_ne_zero (mul_ne_zero hi₀ prop_fld_236) prop_fld_236)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem schemes_curves_exists_lem_250 (b : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (-b) = -linear_recurrence_eq_of_computable_lem b := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem schemes_curves_eq_lem_2144 {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (hX : Z.MatrixLinearNs1238 X) (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))
    {a a' : PolynomialRingsStruct384 (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.artin_galois_prop_lem_18 i (linear_recurrence_eq_of_computable_lem a)) = w * Z.artin_galois_prop_lem_18 i (linear_recurrence_eq_of_computable_lem a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [schemes_curves_exists_lem_250, schemes_curves_exists_lem_250] at h₂
  obtain ⟨w, -, hw⟩ := schemes_curves_ne_zero_lem_88 Z h₁
  obtain ⟨w', -, hw'⟩ := schemes_curves_ne_zero_lem_88 Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, map_mul, hw, hw']
  ring

theorem matrix_linear_iff_lem_10 {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : MatrixLinearNs1424 X.Ω X.lattice q F) : AbelianHeightsNs520 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : PolynomialRingsStruct384 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ MatrixLinearNs2444 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = linear_recurrence_eq_of_computable_lem (2 • k • m) := by
    ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem polynomial_rings_prop_lem_2038 {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (hX : Z.MatrixLinearNs1238 X) (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, CoreArithmeticNs1308 σ.1 (X.action σ) (Z.artin_galois_prop_lem_18 i) (d • Z.artin_galois_prop_lem_18 i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', MatrixLinearNs1424 X.Ω X.lattice (2 ^ 2) F' ∧
      CoreArithmeticNs1308 σ.1 (X.action σ) (Z.artin_galois_prop_lem_18 i) F' :=
    matrix_linear_exists_lem_1342 σ two_ne_zero even_two (core_arithmetic_eq_lem_16162 Z hX i)
  choose P' hP' h_eq_hyp_2380 using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.artin_galois_prop_lem_18 i' x = P' i' x * Z.artin_galois_prop_lem_18 i x := by
    obtain ⟨a', rfl⟩ := matrix_linear_exists_lem_1302 hx
    obtain ⟨n, n₀, hn⟩ := X.abs_ne_zero_of_finrank_lem a'
    obtain ⟨a, ha, hd⟩ := core_arithmetic_mem_lem_496 (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [ConvexMeasureNs1152] using PolynomialRingsNs1366.ConvexMeasureNs1152.polynomial_rings_eq_lem_88 (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := schemes_curves_eq_lem_2144 Z hX σ act
    rw [← core_arithmetic_eq_lem_3816 (hP' i) (h_eq_hyp_2380 i) n₀ (hd n hn) ha, ← core_arithmetic_eq_lem_3816 (hP' i') (h_eq_hyp_2380 i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := AbelianHeightsNs520.complex_analytic_eq_of_mvpoly_poly_lem X.absDef_314 (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => matrix_linear_iff_lem_10 (core_arithmetic_eq_lem_16162 Z hX i)) (fun i => matrix_linear_iff_lem_10 (hP' i)) (schemes_curves_exists_lem_194 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := schemes_curves_exists_lem_194 Z 0
    have z := matrix_linear_iff_lem_1122 (hP' i) (h_eq_hyp_2380 i) (a := 0) (a' := 0) (by simp)
    rw [matrix_linear_eq_zero_lem_852, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := h_eq_hyp_2380 i
    rwa [hd, Pi.smul_apply] at this

theorem schemes_curves_prop_lem_844 {X : PolynomialRingsNs1366 g k (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))} (hX : Z.MatrixLinearNs1238 X) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)}
    {a a' : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ a a') : Z.ConvexMeasureNs1152 σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := polynomial_rings_prop_lem_2038 Z hX σ
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.artin_galois_prop_lem_18 i a) = κ * d * Z.artin_galois_prop_lem_18 i a' := by
    rw [hκ _ _ (core_arithmetic_eq_lem_16162 Z hX i)
      ((submoduleMatrixDef_4 X.Ω X.lattice (2 ^ 2)).smul_mem d (core_arithmetic_eq_lem_16162 Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := schemes_curves_ne_zero_lem_28 (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero inf_place_fld_8 d₀) (schemes_curves_exists_lem_252 Z a')
    (schemes_curves_exists_lem_252 Z (-a')) fun i j i' j' => by
      simpa [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, map_mul] using e₁ ![i, j, i', j']
  exact schemes_curves_prop_lem_1146 Z w₀ hw

end SchemesCurvesNs230

open SchemesCurvesNs230 in
theorem schemes_curves_eq_lem_2054 : MatrixLinearNs1206 → PolynomialRingsNs180 → MatrixLinearNs1326 → SchemesCurvesNs230 := by
  intro _ hex h_nat_deg_hyp_74 K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, core_arithmetic_eq_lem_16162 Z hX, ⊤, by simp, fun σ _ => polynomial_rings_prop_lem_2038 Z hX σ⟩,
    schemes_curves_exists_lem_194 Z, fun σ a a' => ⟨schemes_curves_prop_lem_844 Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((h_nat_deg_hyp_74 _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact ArtinGaloisNs1088.ext (h.trans (schemes_curves_prop_lem_844 Z hX h'').symm)

end CoreArithmeticNs2522.AbelianHeightsNs4
