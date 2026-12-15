import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432Part2
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticNs2912

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}

noncomputable def CombinatoricsGraphNs30.matrixSurjDef {Ω : Matrix (Fin g) (Fin g) ℂ} (h : ComplexAnalyticNs12 Ω) (q₀ : q ≠ 0)
    (j : MatrixStruct42 (Fin g) →+ C)
    (combinatorics_graph_eq_lem_462 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = wittSubspaceDef_170 l) (exponent : ∀ l, j (q • wittSubspaceDef_170 l) = 0) :
    CombinatoricsGraphNs30 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  absDef_314 := h
  ne_zero := q₀
  surjective := combinatorics_graph_eq_lem_462
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨matrixDef_518 Ω, h.complex_analytic_prop_lem_72, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • wittSubspaceDef_170 l = wittSubspaceDef_170 (16 • l) from (map_nsmul (IsMatrixLinearNeZeroPred10 g) 16 l).symm]
      refine (h.complex_analytic_eq_lem_76 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem polynomial_rings_iff_lem_424 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem mvpoly_poly_eq_lem_336 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem mvpoly_poly_sum_eq_lem_46 (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem ArtinGaloisNs3196 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem polynomial_rings_ne_zero_lem_168 (k₀ : k ≠ 0) : artinGaloisDef_112 g k ≠ 0 := by
  unfold artinGaloisDef_112 wittSubspaceDef_174
  positivity

namespace PolynomialRingsNs254

theorem polynomial_rings_ne_zero_lem_448 (a : MatrixStruct42 (Fin g)) : Y.mvpolyPolyDef_1202 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem polynomial_rings_eq_lem_648 {a b : MatrixStruct42 (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.mvpolyPolyDef_1202 a i = c * Y.mvpolyPolyDef_1202 b i := by
  obtain ⟨f, Λ, h⟩ := Y.matrix_linear_eq_of_submodule_lem_32.matrix_linear_exists_lem_94
  obtain ⟨P, hP⟩ := Y.cover.absDef_314.complex_analytic_eq_lem_676
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem polynomial_rings_eq_lem_858 {σ : Γ} {a b : MatrixStruct42 (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.mvpolyPolyDef_1202 a i) = c * Y.mvpolyPolyDef_1202 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => polynomial_rings_ne_zero_lem_448 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (polynomial_rings_eq_lem_648.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def polynomialRingsDef_378 (l : PolynomialRingsStruct432 g k) : MatrixStruct42 (Fin g) :=
  (16 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)

theorem PolynomialRingsNs412.mvpolyPolyDef_1202 {e : ArtinGaloisStruct462 →+* ℂ} {c : ArtinGaloisNs2698 g k m} (h : Y.PolynomialRingsNs412 e c) (l i) :
    Y.mvpolyPolyDef_1202 (polynomialRingsDef_378 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (core_arithmetic_exists_lem_126 (n := 16) (by decide) _)).trans (h i l)

theorem polynomial_rings_eq_lem_1268 (k₀ : k ≠ 0) (hq : q ∣ k) {l : PolynomialRingsStruct432 g k} {x t}
    (h : coreArithmeticDef_2590 l = x + (16 * k * artinGaloisDef_112 g k) • t) :
    Y.cover.map (polynomialRingsDef_378 l) = Y.cover.map (((16 * artinGaloisDef_112 g k : ℕ) : ℝ)⁻¹ • wittSubspaceDef_170
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (artinGaloisDef_112 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (polynomial_rings_ne_zero_lem_168 k₀)
  have e : polynomialRingsDef_378 l = ((16 * artinGaloisDef_112 g (q * r) : ℕ) : ℝ)⁻¹ • wittSubspaceDef_170 x +
    r • q • wittSubspaceDef_170 t := by
    rw [polynomialRingsDef_378, core_arithmetic_eq_lem_118, h, core_arithmetic_lt_lem_298,
      show wittSubspaceDef_170 (_ • t) = _ • wittSubspaceDef_170 t from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem polynomial_rings_eq_lem_1048 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * artinGaloisDef_112 g k) • P = 0) :
    ∃ l : PolynomialRingsStruct432 g k, Y.cover.map (polynomialRingsDef_378 l) = P := by
  have M₀ := polynomial_rings_ne_zero_lem_168 (g := g) k₀
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := core_arithmetic_exists_lem_252 (m := 16 * k * artinGaloisDef_112 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show coreArithmeticDef_2590 (0 : PolynomialRingsStruct432 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (polynomial_rings_eq_lem_1268 k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end PolynomialRingsNs254

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open CategoryTheory in
private theorem matrix_linear_eq_lem_13674 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) :
    ∃ φ : schemesCurvesDef_498 (e '' K) →* Module.End ℤ (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))),
      ∀ σ P, (φ σ P).schemesCurvesDef = schemesCurvesDef_142 (σ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef :=
  ⟨{ toFun σ :=
    (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (A := AbelianHeightsNs338.matrixDef_248 A) (by
       change schemesCurvesDef_794 (RingHom.id ℂ) ≫ P.schemesCurvesDef = _
       simp [schemesCurvesDef_794]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (A := AbelianHeightsNs338.matrixDef_248 A) (by
       change schemesCurvesDef_794 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemesCurvesDef =
         schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 (τ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef
       simp [schemesCurvesDef_794]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem matrix_linear_iff_lem_1242 (K : schemesCurvesDef_174) [NumberField K] {e : ArtinGaloisStruct462 →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : SchemesCurvesNs270 e Λ f) (schemes_curves_eq_lem_248 : ∀ σ : schemesCurvesDef_498
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemesCurvesStruct128 K) (F : SchemesCurvesNs684 A e g) (c : WittSubspaceNs1084 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, PolynomialRingsRepresentsNs e y (f z) → ∃ P,
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp (T z)) ∧
        (∀ (P : SchemesCurvesStruct194 A) y z, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp (T z) →
          (c.SchemesCurvesNs414 P.schemesCurvesDef y ↔ PolynomialRingsRepresentsNs e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).schemesCurvesDef = schemesCurvesDef_142 σ ≫ (F.exp (T z)).schemesCurvesDef →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.surj_exists_lem_12 K fun σ hσ => by
    let τ : schemesCurvesDef_498 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine polynomial_rings_prop_lem_1640 tor (schemes_curves_eq_lem_248 τ).2 (fun w => ?_) (schemes_curves_eq_lem_248 τ).1
    obtain ⟨z, a, q⟩ := (schemes_curves_eq_lem_248 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (schemes_curves_ne_zero_lem_148 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : schemesCurvesDef_674 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.schemes_curves_eq_lem_3046 tor (w := F.exp) ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.schemes_curves_iff_lem_224 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).schemes_curves_eq_lem_2854.1 (SchemesCurvesNs208.SchemesCurvesNs540.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      SchemesCurvesNs208.SchemesCurvesNs540.core_arithmetic_prop_lem_28 c (algebraMap K ArtinGaloisStruct462) e (P := (u z).schemesCurvesDef_356)
      ((hu.co z).schemes_curves_eq_lem_2854.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      schemes_curves_eq_of_inj_lem_12 B e ((SchemesCurvesPointsNs2.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := SchemesCurvesNs208.SchemesCurvesNs540.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').schemes_curves_eq_lem_2854.1 (show c.SchemesCurvesNs540 (u z').schemesCurvesDef _ from (congrArg
      (c.SchemesCurvesNs540 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.combinatorics_graph_eq_lem_1180 {K : schemesCurvesDef_174} [NumberField K] {g k m n q R : ℕ}
    {c : ArtinGaloisNs2698 g k m} {ζ : ArtinGaloisStruct462}
    (v : c.CoreArithmeticModelNs K n) (coreArithmeticDef_826 : c.ConvexMeasureNs1206 ζ q R) {e : ArtinGaloisStruct462 →+* ℂ}
      (he : e ζ = wittSubspaceDef_304 (1 / (artinGaloisDef_112 g k : ℂ) ^ 2)) :
    ∃ (A : SchemesCurvesStruct128 K) (F : SchemesCurvesNs684 A e g) (Y : PolynomialRingsNs254 g q m _ _),
      c.ArtinGaloisNs138 A ∧ F.SchemesCurvesNs554 Y ∧ Y.PolynomialRingsNs412 e c := by
  have k₀ := v.ne_zero
  have M₀ : artinGaloisDef_112 g k ≠ 0 := by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity
  obtain ⟨Ω, κ, h_step_hyp_61992, inf_place_fld_8, table⟩ :=
    coreArithmeticDef_826.table.matrix_linear_eq_of_submodule_matrix_lem_20 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * artinGaloisDef_112 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k)
    (coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k))) = 0 :=
    (congrArg _ core_arithmetic_eq_zero_lem_726).trans (smul_zero _)
  have hy (b) : CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω b = κ * e (c.matrixMatrixDef_44 b) := by
    obtain ⟨b', q⟩ := abelian_heights_eq_lem_2820 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, witt_subspace_eq_lem_3402 h_step_hyp_61992, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40,
      zero_add, core_arithmetic_eq_lem_22874 b', q,
      show wittSubspaceDef_170 ((2 * k) • coreArithmeticDef_2590 b) = (2 * k) • wittSubspaceDef_170
        (coreArithmeticDef_2590 b) from map_nsmul (IsMatrixLinearNeZeroPred10 g) _ _, CoreArithmeticNs2522.matrixMatrixDef_44,
        core_arithmetic_eq_lem_22874]
    simp only [Complex.ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := matrixLinearDef_746 h_step_hyp_61992 k₀ (L := c.submodule_eq_lem_8) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.matrix_linear_prop_of_submodule_abs_lem_6 inf_place_fld_8 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show CoreArithmeticNs2522.matrixMatrixDef_44 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ inf_place_fld_8]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.matrix_linear_eq_zero_of_matrix_sum_lem.trans (by
      simp only [c.matrix_linear_iff_lem_524 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.matrix_linear_exists_lem_94
  have cone := @h.sum_prod_iff_of_submodule_lem _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  have core_arithmetic_eq_zero_lem_680 : PolynomialRingsRepresentsNs e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : schemesCurvesDef_498 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, polynomial_rings_eq_lem_2166, coord, conj⟩ := matrix_linear_iff_lem_1242 K tor
    fun σ => ⟨core_arithmetic_eq_zero_lem_680.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.nat_deg_ne_zero_of_coeff_lem.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.nat_deg_ne_zero_of_coeff_lem.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have combinatorics_graph_eq_lem_462 : Function.Surjective j := F.val_fld_6328.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans coreArithmeticDef_826.dvd
  have exponent (l) : j (q • wittSubspaceDef_170 l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_252 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, coreArithmeticDef_826.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (IsMatrixLinearNeZeroPred10 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := CombinatoricsGraphNs30.matrixSurjDef h_step_hyp_61992 (left_ne_zero_of_mul (hr ▸ k₀)) j combinatorics_graph_eq_lem_462 (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.CoreArithmeticNs218 G ↔ X.CoreArithmeticNs218 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := matrix_linear_eq_lem_13674 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).matrix_linear_eq_lem_2868 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.matrix_linear_eq_zero_of_matrix_sum_lem)
      (submodule_sum_ne_zero_lem _ _ _ _ X _ (theta.1 (CombinatoricsGraphNs30.core_arithmetic_eq_lem_11064 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 core_arithmetic_eq_zero_lem_680, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg SchemesCurvesGaloisNs2.schemesCurvesDef q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (matrixDef_640 Ω a) = _ from hb, show f (matrixDef_640 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have forms (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := combinatorics_graph_eq_lem_462 (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (forms y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (forms y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : PolynomialRingsRepresentsNs e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (polynomial_rings_eq_lem_2166 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end CoreArithmeticNs2522

end
