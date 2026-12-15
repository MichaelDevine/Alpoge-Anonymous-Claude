import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart5
import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2078

namespace CoreArithmeticNs2522

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620 CoreArithmeticNs3620.J CoreArithmeticNs3620.J.MatrixLinearNs1932 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796
open SchemesCurvesNs546 (IsIdealAbsExistsPred abs_le_lem_1890 artin_galois_le_lem_2234)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ}

open CategoryTheory in
theorem matrix_linear_eq_lem_12966 [NumberField K] {A : SchemesCurvesNs602 K} {j : V (Fin g) →+ CoreArithmeticNs2664 A e} (t : SchemesCurvesNs116 A Ω j) :
    ∃ φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (CoreArithmeticNs2664 A e), J.PolynomialRingsNs2238 Ω j φ ∧
      (∀ σ P, (φ σ P).artinGaloisDef_16 = SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16) ∧ ∀ (σ : RingAut ℂ) (γ : CoreArithmeticNs92 K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → CoreArithmeticInjNs2 j φ B σ → IsMatrixLinearPropPred48 j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesNs36.ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl
  have inj : Function.Injective io := SchemesCurvesNs36.inj_prop_lem_106 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : CoreArithmeticNs2664 A e} (q : n • y = 0) : ∃ P, io P = y :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (SchemesCurvesNs36.schemes_curves_eq_lem_2082 sumDef_10) rfl z q
  have fx (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (CoreArithmeticNs2664 A e) :=
    { toFun σ := (val_lt_lem_128 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
        simp [SchemesCurvesNs36.specMap])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.artinGaloisDef_16 =
          SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (τ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16
        simp [SchemesCurvesNs36.specMap]) }
  have convexMeasureDef_662 (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (ν : CoreArithmeticNs92 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
    change SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap e ≫ _ =
      SchemesCurvesNs36.specMap e ≫ SchemesCurvesNs36.specMap (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 2
    exact RingHom.ext q)
  have ga : J.PolynomialRingsNs2238 Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.combinatorics_graph_eq_lem_462 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := SchemesCurvesNs36.abs_exists_of_matrix_lem_2 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_5200 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.IsCombinatoricsGraphNePred (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218, by rw [← ha, ← ha']; exact convexMeasureDef_662 _ γ hσ P⟩ ⟨MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218, by rw [← hb, ← hb']; exact convexMeasureDef_662 _ γ hσ Q⟩

theorem core_arithmetic_eq_of_matrix_lem_428 {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ MatrixLinearNs726} {c : MatrixLinearNs726} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : MatrixLinearNs1224 r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine MatrixLinearNs726.matrix_linear_eq_lem_104 (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → MatrixLinearNs726) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem core_arithmetic_prop_of_surj_lem_8 {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {F : SchemesCurvesNs684 A e g} {χ E} (hχ : MatrixLinearNs316 χ)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) {j : V (Fin g) →+ CoreArithmeticNs2664 (IsNormLePred22 A) e} {φ} (ga : J.PolynomialRingsNs2238 Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : CoreArithmeticNs92 K) B, (∀ z, σ (e z) = e (γ.1 z)) → CoreArithmeticInjNs2 j φ B σ →
      IsMatrixLinearPropPred48 j γ σ fun a b => B a b) {T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] V (Fin g)} (combinatorics_graph_eq_lem_462 : Function.Surjective T)
    (h_step_hyp_26426 : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : ConvexMeasureNs60 g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) :
    ∃ G, ComplexAnalyticNs154 Ω 1 G ∧ (∀ l, j l = 0 → mvpoly_poly_eq_lem_4 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (CoreArithmeticNs1748 Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := artin_galois_eq_lem_5200 e polynomial_rings_iff_lem_218
  obtain ⟨B, G, int, artin_galois_prop_lem_1672, law⟩ := MatrixLinearNs1932.conj ga polynomial_rings_iff_lem_218
  have pair := key σ.1 s B hσ (MatrixLinearNs1932.matrix_linear_prop_lem_90 polynomial_rings_iff_lem_218 int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : ConvexMeasureNs60 g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have statement_type_bridge : of D = 16 • E := core_arithmetic_eq_of_matrix_lem_428 ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (matrix_linear_prop_lem_580 (s := ⟨s.1, s.2⟩) hχ hσ h_step_hyp_26426 hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := combinatorics_graph_eq_lem_462 a
    obtain ⟨y, rfl⟩ := combinatorics_graph_eq_lem_462 b
    rw [hD, hsym, statement_type_bridge, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (artin_galois_prop_lem_1672 eq).1, (artin_galois_prop_lem_1672 eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem SchemesCurvesNs684.core_arithmetic_prop_lem_2340 [NumberField K] {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} (F : SchemesCurvesNs684 A e g) {χ E k}
    (hχ : MatrixLinearNs316 χ) (hE : MatrixLinearNs780 F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, MatrixLinearNs1224 (F.law s) (χ s) E E) : ∃ X : CombinatoricsGraphNs30 g k _ _, F.AbelianHeightsNs8 X := by
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, hC⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_det_hyp_84 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  let T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ convex_measure_exists_lem_240 Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, convex_measure_exists_lem_240]
    congr 3 <;> exact funext fun i => by simp [T, artinGaloisDef_132, mulVec, dotProduct]
  have h_step_hyp_7594 (m : ConvexMeasureNs60 g → ℤ) : T (fun i => m i) = polynomial_rings_ne_zero_of_matrix_abs_lem ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, polynomial_rings_ne_zero_of_matrix_abs_lem, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ CoreArithmeticNs2664 (IsNormLePred22 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ convex_measure_exists_lem_240 Ω a) := by rw [← hper]; rfl
  have h_step_hyp_26426 (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : ConvexMeasureNs60 g → ℤ) : j (T fun i => m i) = 0 := (h_step_hyp_26426 _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : SchemesCurvesNs116 (IsNormLePred22 A) Ω j := ⟨F.dim_eq, h_step_hyp_61992, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact abs_iff_lem_32.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (h_step_hyp_7594 m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 h_det_hyp_84, fun l hl => by
      obtain ⟨l, rfl⟩ := abs_iff_lem_32.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [h_step_hyp_7594, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show polynomial_rings_ne_zero_of_matrix_abs_lem _ = C.det • polynomial_rings_ne_zero_of_matrix_abs_lem l by
        ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have combinatorics_graph_eq_lem_462 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_det_hyp_84)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := matrix_linear_eq_lem_12966 t
  have exp (l) : j (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := by
    obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero h_det_hyp_84).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, h_exp_le_hyp_114, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [h_step_hyp_7594, mulVec_mulVec, q, smul_mulVec, one_mulVec, show polynomial_rings_ne_zero_of_matrix_abs_lem _ = k • polynomial_rings_ne_zero_of_matrix_abs_lem l by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]] at this
  have core_arithmetic_eq_lem_24118 := core_arithmetic_prop_of_surj_lem_8 hχ inv ga key combinatorics_graph_eq_lem_462 h_step_hyp_26426 zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, h_step_hyp_61992, k₀, t.combinatorics_graph_eq_lem_462, fun a z => abs_iff_lem_32.1 (t.ker.1 z), exp, core_arithmetic_eq_lem_24118⟩, ⟨N, hN, hj⟩, mor⟩

end CoreArithmeticNs2522
