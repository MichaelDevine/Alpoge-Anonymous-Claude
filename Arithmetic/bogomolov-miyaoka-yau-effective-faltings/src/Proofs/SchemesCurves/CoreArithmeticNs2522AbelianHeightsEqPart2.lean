import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExistsPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearFinrankPart2
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart12
import Proofs.MatrixLinear.CoreArithmeticNs2522ContMatrixExistsPart2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {K : schemesCurvesDef_174} [NumberField K] {A B : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ}
    {g q k m m' : ℕ} {F : SchemesCurvesNs684 A e g}
  {F' : SchemesCurvesNs684 B e g} {Y : PolynomialRingsNs254 g q m (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462)))
    (schemesCurvesDef_498 (e '' K))}
  {Y' : PolynomialRingsNs254 g q m' (SchemesCurvesGaloisNs2 B (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))}

omit [NumberField K] in
private theorem SchemesCurvesNs684.SchemesCurvesNs554.abelian_heights_eq_lem_2238 (h : F.SchemesCurvesNs554 Y) {σ : schemesCurvesDef_498 (e '' K)}
    {s : primeDef_36 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : SchemesCurvesStruct194 A) :
      Y.action σ (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P) = SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl (s • P) := by
  refine SchemesCurvesGaloisNs2.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (schemesCurvesDef_142 e) P.schemesCurvesDef) =
    CategoryTheory.CategoryStruct.comp (schemesCurvesDef_142 e) (CategoryTheory.CategoryStruct.comp
      (schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462)) P.schemesCurvesDef)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z =>
    (hs z).symm]

private theorem schemes_curves_eq_of_matrix_det_lem {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem SchemesCurvesNs684.SchemesCurvesNs554.schemes_curves_prop_lem_950 (h : F.SchemesCurvesNs554 Y) (h' : F'.SchemesCurvesNs554 Y')
    {U : MatrixStruct42 (Fin g) ≃ₗ[ℝ] MatrixStruct42 (Fin g)}
    (u : Y.PolynomialRingsNs2152 Y' U) (u' : Y'.PolynomialRingsNs2152 Y U.symm) : Isomorphic A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨P', hP'⟩ := Y'.cover.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨T, hT⟩ := u.linear
  have combinatorics_graph_eq_lem_462 (z) : ∃ a, N *ᵥ matrixDef_640 Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) :
    toLin' (N' * T * N⁻¹) (N *ᵥ matrixDef_640 Y.cover.Ω a) = N' *ᵥ matrixDef_640 Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, schemes_curves_eq_of_matrix_det_lem hN, ← mulVec_mulVec, ← hT,
      LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨b, rfl⟩ := combinatorics_graph_eq_lem_462 w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, schemes_curves_eq_of_matrix_det_lem hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine core_arithmetic_eq_lem_21912.schemes_curves_prop_lem_950 F F' (.ofInjectiveEndo _ inj) (fun z =>
    ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := combinatorics_graph_eq_lem_462 z
    obtain ⟨b, rfl⟩ := combinatorics_graph_eq_lem_462 w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e s.1
    let τ : schemesCurvesDef_498 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.abelian_heights_eq_lem_2238 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.abelian_heights_eq_lem_2238 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (ConvexMeasureNs60 g → ℝ) ≃ₗ[ℝ] MatrixStruct42 (Fin g)}
    {E E' a : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ}
  {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)}

omit [NumberField K] in
private theorem SchemesCurvesNs684.IsForm.schemes_curves_eq_lem_2302 (form : F.IsForm Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ matrixDef_640 Y.cover.Ω x)) {x : ConvexMeasureNs60 g →
      ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : ConvexMeasureNs60 g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.val_fld_1082.2.1 (by simpa using hc)⟩

theorem SchemesCurvesNs684.SchemesCurvesNs554.schemes_curves_prop_of_det_lem (h : F.SchemesCurvesNs554 Y) (h' : F'.SchemesCurvesNs554 Y') (h_le_hyp_13532 : N.det ≠ 0)
    (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ matrixDef_640 Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ matrixDef_640 Y'.cover.Ω x))
      (form : F.IsForm Y.cover.Ω N T E)
    (sum_eq_lem_1672 : F'.IsForm Y'.cover.Ω N' T' E') (linear : CombinatoricsGraphNs14 F.complex F'.complex a)
    (conjugate : ∀ s, MatrixLinearNs944 (F.law s) (F'.law s) a a) (hU : ∀ x,
      U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.PolynomialRingsNs2152 Y' U := by
  have kernel (v) (core_arithmetic_eq_lem_15176 : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.schemes_curves_eq_lem_2302 map core_arithmetic_eq_lem_15176
    rw [hU, map', sum_eq_lem_1672.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ core_arithmetic_eq_lem_15176 hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (matrix_eq_lem_308 F.val_fld_1082 F'.val_fld_1082).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM,
      ← schemes_curves_eq_of_matrix_det_lem hN' (matrixDef_640 _ _), hU,
      sum_eq_lem_1672.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.core_arithmetic_exists_lem_774 F' linear
  have point (c : ConvexMeasureNs60 g → ℚ) :
    Y.cover.map (T fun i => c i) = SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : ConvexMeasureNs60 g → ℚ) :
    Y'.cover.map (U (T fun i => c i)) = SchemesCurvesGaloisNs2.schemesCurvesDef_528 B e rfl (φ (F.torsion c)) := by
    rw [hU, map', sum_eq_lem_1672.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_7928 e σ.1
  let s : primeDef_36 K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at core_arithmetic_eq_lem_15176
  obtain ⟨c, hc⟩ := form.schemes_curves_eq_lem_2302 map core_arithmetic_eq_lem_15176
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i =>
    (c i : ZMod n)) i)
  have law := (F.prop_fld_370 s n c c').2 (funext hc').symm
  rw [point, h.abelian_heights_eq_lem_2238 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.abelian_heights_eq_lem_2238 hs, (SchemesCurvesNs684.core_arithmetic_iff_lem_1014 hφ hφ s).1 (conjugate s) n c, law,
    ← point', this]

omit [NumberField K] in
theorem PolynomialRingsNs254.PolynomialRingsNs2152.schemes_curves_exists_of_det_lem (u : Y.PolynomialRingsNs2152 Y' U) (h_le_hyp_13532 : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ matrixDef_640 Y.cover.Ω x))
      (form : F.IsForm Y.cover.Ω N T E)
    (sum_eq_lem_1672 : F'.IsForm Y'.cover.Ω N' T' E') (hE : MatrixLinearNs780 F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.IsArtinGaloisExistsPred326 Y' (4 ^ H) (Y.matrix_linear_prop_lem_2 Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, h_step_hyp_61992, hM, second⟩ := F.det_exists_of_matrix_lem_8 (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt,
        transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by
        norm_num))))).add_posSemidef small)
  refine u.polynomial_rings_exists_of_matrix_lem_2 (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) h_step_hyp_61992 (fun v =>
    ?_) (fun v core_arithmetic_eq_lem_15176 => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, schemes_curves_eq_of_matrix_det_lem hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.schemes_curves_eq_lem_2302 map core_arithmetic_eq_lem_15176
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, sum_eq_lem_1672.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec,
      dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose,
        smul_eq_mul]
    ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open Matrix

theorem ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_950 {K : schemesCurvesDef_174} {g k m : ℕ} {c : ArtinGaloisNs2698 g k m}
    {A B : SchemesCurvesStruct128 K}
    (h : c.ArtinGaloisNs138 A) (h' : c.ArtinGaloisNs138 B) : Isomorphic A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  schemes_curves_prop_lem_506 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem core_arithmetic_eq_lem_6802 : IsPolynomialRingsEqPred1208 := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' coreArithmeticDef_826 h_step_hyp_47612 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := coreArithmeticDef_826.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.combinatorics_graph_eq_lem_1180 coreArithmeticDef_826 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.combinatorics_graph_eq_lem_1180 h_step_hyp_47612 he
  obtain ⟨U, u, u'⟩ := (link.polynomial_rings_eq_lem_3546 v coreArithmeticDef_826.dvd t t').polynomial_rings_prop_lem_1754 (by
    convert link.symm.polynomial_rings_eq_lem_3546 v' coreArithmeticDef_826.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ =>
      ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.schemes_curves_prop_lem_350 (s.schemes_curves_prop_lem_950 s' u u')).schemes_curves_prop_lem_350 (a.schemes_curves_prop_lem_950 a₀)).schemes_curves_prop_lem_950 b

theorem CoreArithmeticNs1606.core_arithmetic_eq_lem_15152 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : CoreArithmeticNs1606 β H) :
    IsDiscrFinrankLePred2 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg matrix_linear_eq_lem_10600 hg good v v' coreArithmeticDef_826 h_step_hyp_47612 a b iso
  obtain ⟨e, -, -, he, -⟩ := coreArithmeticDef_826.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.combinatorics_graph_eq_lem_1180 coreArithmeticDef_826 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.combinatorics_graph_eq_lem_1180 h_step_hyp_47612 he
  obtain ⟨χ, hχ⟩ := matrix_linear_eq_lem_14072 K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.matrix_linear_exists_of_matrix_det_lem_14 Y.cover hN map
  obtain ⟨T', E', sum_eq_lem_1672, h_exp_le_hyp_114⟩ := F'.matrix_linear_exists_of_matrix_det_lem_14 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, artin_galois_le_of_matrix_prime_lem⟩ :=
    h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), matrix_linear_eq_lem_10600⟩ (fun w D lt =>
      (a₀.schemes_curves_prop_lem_950 a).matrix_linear_eq_lem_12950 (good.2 w D lt)) B₀ F' χ E E' hχ hE h_exp_le_hyp_114
    (s.matrix_linear_prop_lem_928 map form hχ) (s'.matrix_linear_prop_lem_928 map' sum_eq_lem_1672 hχ)
    (((b.schemes_curves_prop_lem_350 iso).schemes_curves_prop_lem_350 (a₀.schemes_curves_prop_lem_950 a)).schemes_curves_prop_lem_950 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) S}
    (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p,
      ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.schemes_curves_prop_of_det_lem s' hN hN' map map' form sum_eq_lem_1672 linear conjugate hU
  have u' := s'.schemes_curves_prop_of_det_lem s hN' hN map' map sum_eq_lem_1672 form (swap linear) (fun γ =>
    (swap (conjugate γ).symm).symm) hU'
  refine ArtinGaloisNs2698.polynomial_rings_prop_lem_212 v v' (((dvd_mul_right q q).mul_right _).trans coreArithmeticDef_826.dvd) t t' u
    u'
    (u.schemes_curves_exists_of_det_lem hN map form sum_eq_lem_1672 hE h_exp_le_hyp_114.alternating hU small)
    (u'.schemes_curves_exists_of_det_lem hN' map' sum_eq_lem_1672 form h_exp_le_hyp_114 hE.alternating hU' ?_)
  convert artin_galois_le_of_matrix_prime_lem.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear,
    transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul,
      Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end CoreArithmeticNs2522

end
