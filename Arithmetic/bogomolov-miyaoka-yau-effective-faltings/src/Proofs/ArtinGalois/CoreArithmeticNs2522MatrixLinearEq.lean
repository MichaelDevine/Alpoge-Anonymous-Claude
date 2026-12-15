import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrankPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522ArtinGaloisNs2078
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart17
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExistsPart2

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.WittSubspaceNs492 ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ}

open CategoryTheory in
theorem matrix_linear_eq_lem_12966 [NumberField K] {A : SchemesCurvesPointsNs K}
    {j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 A e} (t : AbelianHeightsNs338.SchemesCurvesNs586 A Ω j) :
    ∃ φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ (AbelianHeightsNs338.schemesCurvesDef_846 A e),
      CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ ∧
      (∀ σ P, (φ σ P).schemesCurvesDef = schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef) ∧
        ∀ (σ : RingAut ℂ) (γ : primeDef_158 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ B σ →
          IsMatrixLinearPropPred48 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesPointsNs2.schemesCurvesDef_528 A (i := algebraMap K artinGaloisDef_782) e rfl
  have inj : Function.Injective io := inj_prop_lem_244 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : AbelianHeightsNs338.schemesCurvesDef_846 A e} (q : n • y = 0) : ∃ P, io P = y :=
    schemes_curves_eq_lem_2704
      (schemes_curves_eq_lem_1518 matrix_eq_lem_1900) rfl z q
  have fx (σ : artinGaloisDef_994 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : artinGaloisDef_994 (e '' K) →* Module.End ℤ (AbelianHeightsNs338.schemesCurvesDef_846 A e) :=
    { toFun σ := (AbelianHeightsNs338.schemesCurvesDef_560 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 (RingHom.id ℂ) ≫ P.schemesCurvesDef = _
        simp [schemesCurvesDef_794])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesPointsNs2.ext (by
        change schemesCurvesDef_794 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemesCurvesDef =
          schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 (τ.1 : ℂ →+* ℂ) ≫ P.schemesCurvesDef
        simp [schemesCurvesDef_794]) }
  have convexMeasureDef_662 (σ : artinGaloisDef_994 (e '' K)) (ν : primeDef_158 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesPointsNs2.ext (by
    change schemesCurvesDef_794 (σ.1 : ℂ →+* ℂ) ≫ schemesCurvesDef_794 e ≫ _ =
      schemesCurvesDef_794 e ≫ schemesCurvesDef_794 (ν.1 : artinGaloisDef_782 →+* artinGaloisDef_782) ≫ _
    rw [← Category.assoc, ← Category.assoc, schemes_curves_eq_lem_1108, schemes_curves_eq_lem_1108]
    congr 2
    exact RingHom.ext q)
  have ga : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := schemes_curves_mem_lem_392 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_2418 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.schemes_curves_prop_lem_22 (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by
        rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218, by
        rw [← ha, ← ha']; exact convexMeasureDef_662 _ γ hσ P⟩ ⟨CombinatoricsGraphNs38.matrix_linear_mem_lem_1532 polynomial_rings_iff_lem_218, by
          rw [← hb, ← hb']; exact convexMeasureDef_662 _ γ hσ Q⟩

theorem core_arithmetic_eq_of_matrix_lem_428 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ MatrixLinearNs726} {c : MatrixLinearNs726}
    {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : MatrixLinearNs1224 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ,
      R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine MatrixLinearNs726.matrix_linear_eq_lem_104 (((isUnit_transpose _).2 hr).mul_left_cancel
    (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → MatrixLinearNs726) = 16 • E.map (↑) from map_nsmul
    (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem core_arithmetic_prop_of_surj_lem_8 {A : SchemesCurvesStruct128 K} {F : SchemesCurvesNs684 A e g} {χ E}
    (hχ : MatrixLinearNs316 χ)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) {j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846
      (AbelianHeightsNs338.matrixDef_248 A) e} {φ} (ga : CombinatoricsGraphNs38.MatrixLinearNs1320 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : primeDef_158 K) B, (∀ z, σ (e z) = e (γ.1 z)) →
      CombinatoricsGraphNs38.IsMatrixLinearExistsPred562 j φ B σ →
      IsMatrixLinearPropPred48 j γ σ fun a b => B a b) {T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] MatrixStruct42 (Fin g)}
        (combinatorics_graph_eq_lem_462 : Function.Surjective T)
    (h_step_hyp_26426 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : ConvexMeasureNs60 g → ℤ,
      j (T fun i => m i) = 0)
    (hsym : ∀ x y, wittSubspaceDef_82 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : artinGaloisDef_994 (e '' K)) :
    ∃ G, ComplexAnalyticNs112 Ω 1 G ∧ (∀ l, j l = 0 → complex_analytic_prop_lem_48 1 (16 • l) G = G) ∧ ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42 (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        φ σ (j a) = j (U a) ∧
        σ.1 (matrixDef_518 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (wittSubspaceDef_304 (16 * wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (16 * wittSubspaceDef_82
            (U a) (U b)) := by
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := artin_galois_eq_lem_2418 e polynomial_rings_iff_lem_218
  obtain ⟨B, G, int, artin_galois_prop_lem_1672, law⟩ := CombinatoricsGraphNs38.matrix_linear_exists_lem_556 ga polynomial_rings_iff_lem_218
  have pair := key σ.1 s B hσ (CombinatoricsGraphNs38.matrix_linear_prop_lem_674 polynomial_rings_iff_lem_218 int fun n n0 =>
    (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_,
      toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : ConvexMeasureNs60 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have statement_type_bridge : of D = 16 • E := core_arithmetic_eq_of_matrix_lem_428 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrix_linear_prop_lem_580 (s := ⟨s.1, s.2⟩) hχ hσ h_step_hyp_26426 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * wittSubspaceDef_82 a b := by
    obtain ⟨x, rfl⟩ := combinatorics_graph_eq_lem_462 a
    obtain ⟨y, rfl⟩ := combinatorics_graph_eq_lem_462 b
    rw [hD, hsym, statement_type_bridge, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (artin_galois_prop_lem_1672 eq).1, (artin_galois_prop_lem_1672 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem SchemesCurvesNs684.core_arithmetic_prop_lem_2340 [NumberField K] {A : SchemesCurvesStruct128 K} (F : SchemesCurvesNs684 A e g)
    {χ E k}
    (hχ : MatrixLinearNs316 χ) (hE : MatrixLinearNs780 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) : ∃ X : CombinatoricsGraphNs30 g k _ _, F.AbelianHeightsNs8 X := by
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, hC⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (R : Type) [CommRing R] :
    (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_det_hyp_84 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  let T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] MatrixStruct42 (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ matrixDef_640 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, matrixDef_640]
    congr 3 <;> exact funext fun i => by simp [T, matrixDef_856, mulVec, dotProduct]
  have h_step_hyp_7594 (m : ConvexMeasureNs60 g → ℤ) :
    T (fun i => m i) = wittSubspaceDef_170 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, wittSubspaceDef_170, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : MatrixStruct42 (Fin g) →+ AbelianHeightsNs338.schemesCurvesDef_846 (AbelianHeightsNs338.matrixDef_248 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ matrixDef_640 Ω a) := by rw [← hper]; rfl
  have h_step_hyp_26426 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : ConvexMeasureNs60 g → ℤ) : j (T fun i => m i) = 0 := (h_step_hyp_26426 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : AbelianHeightsNs338.SchemesCurvesNs586 (AbelianHeightsNs338.matrixDef_248 A) Ω j := ⟨F.dim_eq, h_step_hyp_61992, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact schemes_curves_iff_lem_120.2 ⟨_, (P.injective (by
        rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_step_hyp_7594 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_det_hyp_84, fun l hl => by
      obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_120.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_step_hyp_7594, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        show wittSubspaceDef_170 _ = C.det • wittSubspaceDef_170 l by
        ext <;> simp [wittSubspaceDef_170], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, hN, hj⟩
  have hsym (x y) : wittSubspaceDef_82 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [T, wittSubspaceDef_82, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have combinatorics_graph_eq_lem_462 : Function.Surjective T :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_det_hyp_84)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := matrix_linear_eq_lem_12966 t
  have exp (l) : j (k • wittSubspaceDef_170 l) = 0 := by
    obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_det_hyp_84).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_exp_le_hyp_114, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_step_hyp_7594, mulVec_mulVec, q, smul_mulVec, one_mulVec,
      show wittSubspaceDef_170 _ = k • wittSubspaceDef_170 l by ext <;> simp [wittSubspaceDef_170]] at this
  have core_arithmetic_eq_lem_24118 := core_arithmetic_prop_of_surj_lem_8 hχ inv ga key combinatorics_graph_eq_lem_462 h_step_hyp_26426 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_step_hyp_61992, k₀, t.surjective, fun a z => schemes_curves_iff_lem_120.1 (t.ker.1 z), exp,
    core_arithmetic_eq_lem_24118⟩, ⟨N, hN, hj⟩, mor⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.WittSubspaceNs914
    ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522

open Matrix Module NumberField Height

theorem artin_galois_eq_of_discr_finrank_lem {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ}
    (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, ArtinGaloisNs2078 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x,
        σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := norm_le_of_discr_finrank_lem hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl,
    (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((Arithmetic2.GoodReduction.abelian_heights_le_of_norm_lem_6 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_,
      fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem artin_galois_eq_lem_7928 (e : artinGaloisDef_782 →+* ℂ) (σ : RingAut ℂ) :
    ∃ γ : RingAut artinGaloisDef_782, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ artinGaloisDef_782 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ artinGaloisDef_782 := IsAlgClosure.normal ℚ artinGaloisDef_782
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal artinGaloisDef_782).toRingEquiv, τ.restrictNormal_commutes artinGaloisDef_782⟩

variable {K : artinGaloisDef_1604} {A : SchemesCurvesStruct128 K} {e : artinGaloisDef_782 →+* ℂ} {g k N M : ℕ}

theorem SchemesCurvesNs684.convex_measure_le_lem_3732 (F : SchemesCurvesNs684 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : SchemesCurvesStruct194 A, N • P = 0 ∧ SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.val_fld_6328.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_,
    (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.prop_fld_370 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : ConvexMeasureNs60 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem SchemesCurvesNs684.artin_galois_prop_of_discr_finrank_lem_2 [NumberField K] (F : SchemesCurvesNs684 A e g) {X : CombinatoricsGraphNs30 g k _ _}
    (c : F.AbelianHeightsNs8 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 A w) :
    ∃ (L : artinGaloisDef_1604) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (ArtinGaloisNs2628.towerConst D * (n * n.factorial + n + 1)) ∧
        ∀ σ : schemesCurvesDef_498 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := schemes_curves_finite_lem_40 matrix_eq_lem_1900
    (AbelianHeightsNs338.matrixDef_248 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ :=
    ArtinGaloisNs2628.artin_galois_iff_of_finrank_ncard_lem (DistribMulAction.toAddMonoidEnd (primeDef_158 K)
    (SchemesCurvesStruct92 (AbelianHeightsNs338.matrixDef_248 A))) fin
    ((matrix_eq_lem_1900 _ (AbelianHeightsNs338.matrixDef_248 A) _ N₀).2.le.trans
      (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (schemes_curves_mem_lem_170 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  refine ⟨L, ‹_›, deg, core_arithmetic_le_of_log_abs_lem_4 hK size (ideal_norm_ideal_le_of_finrank_lem_4 deg S fun w hw hf γ i =>
    (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.convex_measure_le_lem_3732 N₀ hy
  obtain ⟨γ, hγ⟩ := artin_galois_eq_lem_7928 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : primeDef_36 K) • P =
    P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine SchemesCurvesGaloisNs2.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (schemesCurvesDef_142 e) P.schemesCurvesDef) =
    CategoryTheory.CategoryStruct.comp (schemesCurvesDef_142 e)
      (CategoryTheory.CategoryStruct.comp (schemesCurvesDef_142 (γ : artinGaloisDef_782 →+* artinGaloisDef_782))
        P.schemesCurvesDef)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : artinGaloisDef_782 →+* artinGaloisDef_782) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem CombinatoricsGraphNs30.artin_galois_exists_lem_120 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.matrix_linear_prop_lem_16 b x = 0 ∨ ∃ (n : ℤ) (r : CoreArithmeticStruct10 (Fin g) M),
      X.matrix_linear_prop_lem_16 b x = wittSubspaceDef_304 (1 / M ^ 2) ^ n * matrixMatrixDef_44 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = core_arithmetic_eq_lem_118 M l := by
    rw [core_arithmetic_eq_lem_118, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold CombinatoricsGraphNs30.matrix_linear_prop_lem_16
  split_ifs
  · exact .inr (witt_subspace_eq_lem_3402 X.absDef_314 _ b ▸ abelian_heights_exists_of_matrix_lem X.absDef_314 M₀ d l b)
  · exact .inl rfl

theorem CombinatoricsGraphNs30.log_height_exists_lem_8 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (matrixMatrixDef_44 M X.Ω b₀)⁻¹ * X.matrix_linear_prop_lem_16 a x = z.i y ∧
      logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  rw [eq] at hκ
  rcases X.artin_galois_exists_lem_120 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← matrix_exists_lem_98,
      core_arithmetic_eq_lem_5658 (t := 0) 1 (by push_cast; field_simp; ring), matrix_linear_ne_zero_lem_794])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ inf_place_fld_8, mul_left_comm,
      inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (matrix_le_lem_192 _ _ _)

theorem CombinatoricsGraphNs30.artin_galois_prop_lem_704 {C : Type} [AddCommGroup C] {Γ} (X : CombinatoricsGraphNs30 g k C Γ) (M₀ : M ≠ 0)
    (d : 16 * k ∣ M)
    {c ε θ} (finrankDef_12 : MatrixStruct30 e X.Ω c ε θ) {b₀} (n₀ : matrixMatrixDef_44 M X.Ω b₀ ≠ 0) (a) {m : ℕ}
      (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((matrixMatrixDef_44 M X.Ω b₀)⁻¹ • X.matrix_linear_prop_lem_16 a) x) := by
  have alg (y : artinGaloisDef_782) : IsAlgebraic ℚ (e y) :=
    ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have mvpolyPolyDef_720 (j : ℕ) (r : CoreArithmeticStruct10 (Fin g) j) : matrixMatrixDef_44 j X.Ω r = c * e (θ (wittSubspaceDef_624 r)) :=
    .trans (congrArg (matrixDef_518 X.Ω) (by
      ext <;> simp [matrixDef_680, wittSubspaceDef_998,
        wittSubspaceDef_624])) (finrankDef_12.mvpolyPolyDef_720 (wittSubspaceDef_624 r))
  have root (j : ℕ) : wittSubspaceDef_304 (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) :=
    ((finrankDef_12.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.artin_galois_exists_lem_120 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [mvpolyPolyDef_720] at n₀
  rw [v, mvpolyPolyDef_720 M, mvpolyPolyDef_720 (M * m), root, mul_left_comm, inv_mul_eq_div,
    mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

end CoreArithmeticNs2522

end
