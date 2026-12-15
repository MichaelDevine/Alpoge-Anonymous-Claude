import Proofs.CoreArithmetic.PCoreArithmeticIffPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (WittSubspaceNs8)
open ComplexAnalyticNs6.WittSubspaceNs1056 (core_arithmetic_mem_lem_1270 core_arithmetic_eq_lem_9828 core_arithmetic_eq_lem_19226 matrix_linear_mem_lem_1780 matrix_eq_lem_818 core_arithmetic_mem_lem_1142)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N N' N'' : ℕ} {c : MatrixLinearNs44 μ n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {A B R : Type} [CommRing A] [CommRing B]
  [CommRing R]

theorem matrix_linear_eq_of_mvpoly_poly_lem_24 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') R)
    (Q : MvPolynomial (Fin N) A) : artin_galois_le_lem_2234 φ' h (artin_galois_le_lem_2234 φ g Q) = artin_galois_le_lem_2234 (φ'.comp φ) (g.map φ' * h) Q := by
  refine (MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom _ _) _ _ Q).trans (congrArg₂ (MvPolynomial.eval₂ · · Q)
    (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _) ?_)
  rw [sum_eq_lem_322, Matrix.map_mul, ← mulVec_mulVec]
  exact congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval₂Hom_C _ _ _) (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
theorem matrix_linear_eq_lem_2414 (φ : A →+* B) (Q : MvPolynomial (Fin N) A) : artin_galois_le_lem_2234 φ 1 Q = MvPolynomial.map φ Q := by
  rw [artin_galois_le_lem_2234, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, MvPolynomial.map_eq_eval₂Hom_C_comp]; rfl
theorem mvpoly_poly_eq_lem_1088 (φ : A →+* B) (φ' : B →+* R) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    MvPolynomial.map φ' (artin_galois_le_lem_2234 φ g Q) = artin_galois_le_lem_2234 (φ'.comp φ) (g.map φ') Q := by rw [← matrix_linear_eq_lem_2414, matrix_linear_eq_of_mvpoly_poly_lem_24, Matrix.mul_one]
theorem matrix_linear_eq_lem_10842 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (h : Matrix (Fin N') (Fin N'') B) (Q : MvPolynomial (Fin N) A) :
    artin_galois_le_lem_2234 φ (g * h) Q = artin_galois_le_lem_2234 (.id B) h (artin_galois_le_lem_2234 φ g Q) := (matrix_linear_eq_of_mvpoly_poly_lem_24 φ (.id B) g h Q).symm
theorem matrix_linear_eq_lem_1518 (φ : A →+* B) (g : Matrix (Fin N) (Fin N') B) (Q : MvPolynomial (Fin N) A) :
    artin_galois_le_lem_2234 (.id B) g (MvPolynomial.map φ Q) = artin_galois_le_lem_2234 φ g Q := by rw [← matrix_linear_eq_lem_2414, ← matrix_linear_eq_lem_10842, Matrix.one_mul]
theorem matrix_linear_eq_of_matrix_lem_490 {m : ℕ} {S : Matrix (Fin N) (Fin m) ℂ} {T : Matrix (Fin N') (Fin m) ℂ} (h : ∀ x, S *ᵥ x = 0 ↔ T *ᵥ x = 0) :
    S.rank = T.rank := add_right_cancel (S.mulVecLin.finrank_range_add_finrank_ker.trans
  ((Submodule.ext h : LinearMap.ker S.mulVecLin = LinearMap.ker T.mulVecLin) ▸ T.mulVecLin.finrank_range_add_finrank_ker.symm))
theorem core_arithmetic_eq_lem_1748 {E : Matrix (Fin N) (Fin D.n) ℂ} {X : Matrix (Fin D.n) (Fin N) ℂ} {S : Matrix (Fin N') (Fin D.n) ℂ} (e : E * X = 1)
    (h : ∀ x, E *ᵥ x = 0 → S *ᵥ x = 0) : S * X * E = S := ext_iff_mulVec.2 fun x => by
  rw [← sub_eq_zero, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]
  exact h _ (by rw [mulVec_sub, mulVec_mulVec, e, one_mulVec, sub_self])
theorem matrix_linear_eq_of_ideal_lem {F : Type} [CommRing F] {m : ℕ} {ι : Type} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (e : E * X = 1)
    {S T : Matrix ι (Fin N) F} (h : S * E = T * E) : S = T := by
  simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using congrArg (· * X) h
theorem det_eq_zero_lem_14 {a b : CoreArithmeticNs1920 N B} (h : IsUnit (a * b)) : IsUnit a :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (det_mul a b ▸ (isUnit_iff_isUnit_det _).1 h))
theorem matrix_linear_eq_zero_lem_758 (hy : y ∈ D.X) {s : ℂ} (hs : s * s = -1) {q : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ q = s • q) : ad D.L ℂ q ^ 3 = 0 :=
  ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact ComplexAnalyticNs6.WittSubspaceNs1056.complexAnalyticDef_128 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) hs (ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 (core_arithmetic_mem_lem_1270 hy)) (ComplexAnalyticNs6.WittSubspaceNs1056.shift e) x

section
variable {P : MatrixLinearNs1610 A N n} {φ : A →+* μ.M} {𝓔 : Matrix (Fin N) (Fin D.n) μ.M} (ok : P.ConvexMeasureSitesNs2) (re : Real c P φ 𝓔)
include ok re
theorem matrix_linear_mem_lem_2720 (U : AddSubmonoid (IsPolynomialRingsEqPred490 D.n μ.M)) (s : ∀ a, ∀ r ∈ U, φ a • r ∈ U) (h : ∀ w b, c.row w b ∈ U) (i : Fin N) :
    𝓔 i ∈ U := by
  obtain ⟨k, z, r, e⟩ := Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  choose w b p using fun j => (r j).2
  refine (congrArg (· ∈ U) ?_).mp (U.sum_mem (t := univ) fun j _ => s (z j) _ (h (w j) (b j)))
  simp only [← matrix_linear_eq_lem_6964 re, ← smul_vecMul, ← sum_vecMul]
  refine (congrArg (· ᵥ* 𝓔) (funext fun l => ?_)).trans (single_one_vecMul i 𝓔)
  simpa [p, Pi.single_apply, apply_ite φ] using congrArg φ (congrFun e l)
theorem matrix_abs_eq_zero_lem_4 {u v : IsPolynomialRingsEqPred490 D.n μ.M} (h : ∀ w b, c.row w b ⬝ᵥ u = c.row w b ⬝ᵥ v) : 𝓔 *ᵥ u = 𝓔 *ᵥ v := funext fun i =>
  matrix_linear_mem_lem_2720 ok re ⟨⟨{r | r ⬝ᵥ u = r ⬝ᵥ v}, fun a b => by simp only [Set.mem_setOf_eq, add_dotProduct] at *; rw [a, b]⟩, by simp⟩
    (fun _ _ a => (smul_dotProduct _ _ _).trans ((congrArg _ a).trans (smul_dotProduct _ _ _).symm)) h i
theorem matrix_linear_eq_zero_of_matrix_lem_64 {Y : Matrix (Fin D.n) (Fin N) μ.M} (e : 𝓔 * Y = 1) : (∀ b, c.row [] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = 0) ∧
    ∀ i b, c.row [i] b ⬝ᵥ Y *ᵥ (φ ∘ P.h) = if i = b then -1 else 0 := by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  simp only [← matrix_linear_eq_lem_6964 re, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec, ← φ.map_dotProduct, ok.sumDef_80]
  refine ⟨fun b => ?_, fun i b => by split_ifs <;> simp⟩
  have a := congrArg (· *ᵥ Y *ᵥ (φ ∘ P.h)) (re.lie.2 (Y *ᵥ (φ ∘ P.h)))
  simp only [← mulVec_mulVec, show ∀ x, ad D.L μ.M x *ᵥ x = 0 from fun x => funext fun k =>
    CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 x x) k), mulVec_zero] at a
  have g := congrArg (fun M => φ ∘ (M *ᵥ P.h)) ok.matrixLinearDef_1292.2
  simp only [mulVec_mulVec _ 𝓔, e, one_mulVec, MatrixLinearNs1610.ad] at a
  simp only [← mulVec_mulVec, sum_eq_lem_322 φ P.l (_ *ᵥ _), sum_eq_lem_322 φ (cont_eq_lem_14 _ _), matrix_eq_lem_374, ← a, mulVec_zero, neg_mulVec] at g
  exact neg_eq_zero.1 ((map_neg φ _).symm.trans (congrFun g b).symm)
end
theorem lift (hy : y ∈ D.X) {ι κ : Type} {S : Matrix ι κ μ.M} {S'} (h : MatrixLinearNs1360 μ y S S') {ε : μ.O y →ₐ[ℂ] ℂ} (e : ∀ a, ε a = μ.val y a) :
    ∃ S₁ : Matrix ι κ (μ.O y), S₁.map (μ.O y).val.toRingHom = S ∧ S₁.map ε.toRingHom = S' :=
  ⟨of fun i j => ⟨_, (h i j).1⟩, rfl, Matrix.ext fun i j => (e _).trans (h i j).2⟩

theorem matrix_linear_prop_lem_1014 (ch : PureShimura.N.PolynomialRingsMapsNs) (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) : IsMatrixLinearExistsPred404 :=
    fun D s l H ν 𝒬 E₀ sh ⟨_, ⟨rk, convexMeasureDef_642, linear_recurrence_eq_lem_476, abelianHeightsDef_526, _⟩, matrixLinearDef_936⟩ K μ c A _ P φ 𝓔 y ε ok re r v => by
  have hy := r.1
  obtain ⟨⟨h_computable_hyp_24, core_arithmetic_iff_lem_206⟩, -, core_arithmetic_le_lem_3670⟩ := sh.inv
  replace core_arithmetic_iff_lem_206 := fun g => (core_arithmetic_iff_lem_206 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_computable_hyp_24.factorial_ne_zero)⟩ g).1
  rw [← sh.submodule_eq_lem_354.1] at core_arithmetic_iff_lem_206 core_arithmetic_le_lem_3670
  have o : ∀ i k, 𝓔 i k ∈ μ.O y := matrix_linear_mem_lem_2720 ok re ⟨⟨{r | ∀ k, r k ∈ μ.O y}, fun a b k => add_mem (a k) (b k)⟩, fun _ => zero_mem _⟩
    (fun a _ b k => mul_mem (v a).1 (b k)) (coeff_le_lem_120 r)
  have ev : MatrixLinearNs1360 μ y 𝓔 (𝓔.map (μ.val y)) := fun i k => ⟨o i k, rfl⟩
  refine ⟨o, ?_⟩
  generalize 𝓔.map (μ.val y) = V at ev
  have mv := fun (z : IsPolynomialRingsEqPred490 D.n ℂ) i => PolynomialRingsNs1928.sum_eq_lem_42 hy (ev i) fun k => PolynomialRingsNs1928.const hy (z k)
  have lm : ∀ z, V * ad D.L ℂ z = P.ad ε (V *ᵥ z) * V := fun z => Matrix.ext fun i j =>
    (ev.mul hy (MatrixLinearNs1360.ad hy fun k => PolynomialRingsNs1928.const hy (z k)) i j).2.symm.trans ((congrArg (fun M => μ.val y (M i j)) (re.lie.2 _)).trans
      ((MatrixLinearNs1360.cont_eq_lem_14 hy (fun _ _ _ => v _) (mv z)).mul hy ev i j).2)
  have convexMeasureDef_652 : ∀ w b, μ.val y ∘ c.row w b = (ε ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 w b) ᵥ* V := fun w b => matrix_linear_eq_lem_6964 re w b ▸ funext fun k =>
    (PolynomialRingsNs1928.sum_eq_lem_42 hy (fun i => v _) fun i => ev i k).2
  have matrix_linear_eventually_lem_148 : ∀ x, V *ᵥ x = 0 ↔ MatrixLinearNs650 D x := fun x => ⟨fun h => (((idealSubmoduleDef D K μ _ c).2 y r).1 x).2.2.1 fun w b _ => by
    rw [convexMeasureDef_652, ← dotProduct_mulVec, h, dotProduct_zero], fun h => funext fun i => (mv x i).2.symm.trans ((congrArg _ (congrFun
      ((matrix_abs_eq_zero_lem_4 ok re fun w b => ((idealSubmoduleDef D K μ _ c).1 x h w b).trans (dotProduct_zero _).symm).trans (mulVec_zero _)) i)).trans
        (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2)⟩
  obtain ⟨Y, hY⟩ := matrix_eq_lem_28 ((matrix_linear_eq_of_matrix_lem_490 fun x => (matrix_linear_eventually_lem_148 x).trans (linear_recurrence_eq_lem_476 x).symm).trans rk)
  obtain ⟨X, hX⟩ := matrix_eq_lem_28 rk
  obtain ⟨SchemesCurvesAlgebraNs, hM⟩ := matrix_eq_lem_28 re.lie.1
  have artinGaloisDef_1574 : ∀ w b z, PolynomialRingsNs1928 μ y (c.row w b ⬝ᵥ SchemesCurvesAlgebraNs *ᵥ (φ ∘ P.h)) z → (μ.val y ∘ c.row w b) ⬝ᵥ Y *ᵥ (ε ∘ P.h) = z := fun w b z e => by
    rw [← matrix_linear_eq_lem_6964 re, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec] at e
    rw [convexMeasureDef_652, ← dotProduct_mulVec, mulVec_mulVec, hY, one_mulVec]
    exact (PolynomialRingsNs1928.sum_eq_lem_42 hy (fun i => v _) fun i => v _).2.symm.trans e.2
  obtain ⟨p, p1, -, -, -, core_arithmetic_iff_lem_736⟩ := matrix_linear_exists_lem_288 artinGaloisDef_260 idealSubmoduleDef r (fun b => artinGaloisDef_1574 _ _ _ ((matrix_linear_eq_zero_of_matrix_lem_64 ok re hM).1 b ▸ PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy)) fun i b => artinGaloisDef_1574 _ _ _ (by
    rw [(matrix_linear_eq_zero_of_matrix_lem_64 ok re hM).2]; split_ifs; exacts [(PolynomialRingsNs1928.mvpoly_poly_eq_lem hy).mvpoly_poly_eq_lem_14 hy, PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy])
  rw [← matrix_linear_eventually_lem_148, mulVec_sub, mulVec_mulVec, hY, one_mulVec, sub_eq_zero] at core_arithmetic_iff_lem_736
  have core_arithmetic_eq_lem_15772 := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy
  have valDef_38 : V * X * E₀ = V := core_arithmetic_eq_lem_1748 hX fun x h => (matrix_linear_eventually_lem_148 x).2 ((linear_recurrence_eq_lem_476 x).1 h)
  refine ⟨?_, fun g gi => ?_⟩
  · have ex : ∀ Z, ad D.L ℂ Z ^ 3 = 0 → Lie.matrixDef_140 s.L (E₀ *ᵥ Z) * E₀ = E₀ * D.e2 Z ∧ Lie.matrixDef_140 s.L (E₀ *ᵥ Z) ∈ MatrixLinearNs1452.G H ⊤ ⊤ := fun Z z =>
      ⟨by simp only [Lie.matrixDef_140, PolynomialRingsNs280.e2, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, sq, ← Matrix.mul_assoc E₀, convexMeasureDef_642, Matrix.mul_assoc (ad s.L ℂ _)], core_arithmetic_le_lem_3670 _ (matrix_linear_eq_of_ideal_lem hX (by
          simpa only [pow_three, ← Matrix.mul_assoc E₀, convexMeasureDef_642, Matrix.mul_assoc (ad s.L ℂ _), Matrix.mul_zero, Matrix.zero_mul]
            using congrArg (E₀ * ·) z))⟩
    have t := (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.1.2
    have e1 : D.artinGaloisDef_152 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y := (((ch D).1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).2 y hy).1 ▸ core_arithmetic_eq_lem_19226 D.mem _
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q, D.artinGaloisDef_152 y *ᵥ q = I • q ∧ CombinatoricsGraphNs1064.P.E D y *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀) = -I • mvpoly_poly_eq_lem_10 y + p - q :=
      ⟨p - I • (mvpoly_poly_eq_lem_10 y - CombinatoricsGraphNs1064.P.E D y *ᵥ mvpoly_poly_eq_lem_10 D.y₀), by rw [mulVec_sub, p1, mulVec_smul, ← t, core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy), smul_sub I p],
        by rw [mulVec_smul]; module⟩
    obtain ⟨a1, a2⟩ := ex (-D.co D.y₀ y) (matrix_linear_eq_zero_lem_758 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 ComplexAnalyticNs6.WittSubspaceNs1056.artinGaloisDef_232 (by rw [mulVec_neg, e1, smul_neg]))
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ex q (matrix_linear_eq_zero_lem_758 hy I_mul_I witt_subspace_eq_lem_336)
    have m := mul_mem a2 polynomial_rings_eq_lem_4406
    have z : (Lie.matrixDef_140 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.matrixDef_140 s.L (E₀ *ᵥ q) * E₀) *ᵥ (-I • mvpoly_poly_eq_lem_10 y + p) = E₀ *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀) := by
      have z0 : ∀ u, D.artinGaloisDef_152 y *ᵥ u = I • u → ad D.L ℂ q *ᵥ u = 0 := fun u e => by
        rw [← matrix_linear_mem_lem_1780 e, mulVec_mulVec, CombinatoricsGraphNs1064.P.matrixLinearDef_184 hy witt_subspace_eq_lem_336, zero_mulVec]
      have matrix_linear_mem_lem_1776 : ad D.L ℂ q *ᵥ (-I • mvpoly_poly_eq_lem_10 y + p) = -q := by
        rw [mulVec_add, z0 p p1, add_zero, mulVec_smul, matrix_eq_lem_1910, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ q = _ from witt_subspace_eq_lem_336, neg_smul_neg, smul_smul,
          I_mul_I, neg_one_smul]
      rw [Matrix.mul_assoc, mvpoly_poly_eq_lem_1986, ← Matrix.mul_assoc, a1, ← mulVec_mulVec, ← mulVec_mulVec, show D.e2 q *ᵥ _ = _ from Eq.trans (by
        rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_linear_mem_lem_1776, mulVec_neg, z0 q witt_subspace_eq_lem_336, neg_zero,
          smul_zero, add_zero, sub_eq_add_neg]) core_arithmetic_exists_lem_182.symm, mulVec_mulVec _ (D.e2 _), ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem e1, one_mulVec]
    generalize Lie.matrixDef_140 s.L (E₀ *ᵥ -D.co D.y₀ y) * Lie.matrixDef_140 s.L (E₀ *ᵥ q) = k at m z
    obtain ⟨u, abs_exists_lem_148⟩ := ((core_arithmetic_iff_lem_206 k).1 m).1
    have matrixLinearDef_1624 : k * E₀ * Y * V = k * E₀ := core_arithmetic_eq_lem_1748 hY fun x h => by rw [← mulVec_mulVec, (linear_recurrence_eq_lem_476 x).2 ((matrix_linear_eventually_lem_148 x).1 h), mulVec_zero]
    have matrixLinearDef_900 : ∀ x, k * E₀ * Y * P.ad ε (V *ᵥ x) = ad s.L ℂ ((k * E₀) *ᵥ x) * (k * E₀ * Y) := fun x => matrix_linear_eq_of_ideal_lem hY (by
      rw [Matrix.mul_assoc _ _ V, ← lm, ← Matrix.mul_assoc, Matrix.mul_assoc (ad _ _ _), matrixLinearDef_1624, Matrix.mul_assoc, convexMeasureDef_642,
        ← Matrix.mul_assoc, abs_exists_lem_148, mulVec_mulVec, Matrix.mul_assoc])
    refine ⟨k * E₀ * Y, k, m, ⟨det_eq_zero_lem_14 (b := V * X) (by
      rwa [← Matrix.mul_assoc, matrixLinearDef_1624, Matrix.mul_assoc, hX, mul_one]), fun x => ?_, ?_⟩, matrixLinearDef_1624⟩
    · simpa only [mulVec_mulVec, hY, one_mulVec] using matrixLinearDef_900 (Y *ᵥ x)
    · rw [core_arithmetic_iff_lem_736, matrixLinearDef_900, z, matrix_linear_eq_of_ideal_lem hX ((convexMeasureDef_642 _).symm.trans (((congrArg _ (matrix_linear_eq_zero_lem_1314 _ _))).trans matrixLinearDef_936))]
  have u := (isUnit_iff_isUnit_det _).1 gi.1
  have lE : ∀ x, g * V * ad D.L ℂ x = ad s.L ℂ ((g * V) *ᵥ x) * (g * V) := fun x => by
    rw [Matrix.mul_assoc, lm, ← Matrix.mul_assoc, gi.2.1, mulVec_mulVec, Matrix.mul_assoc]
  have abs_exists_lem_12 : ∀ x, (g * V) *ᵥ x = 0 ↔ MatrixLinearNs650 D x := fun x => by
    rw [← matrix_linear_eventually_lem_148, ← mulVec_mulVec]; exact ⟨eq_zero_of_mulVec_eq_zero u.ne_zero, fun h => by rw [h, mulVec_zero]⟩
  have mvpolyPolyDef_420 := lE (-I • mvpoly_poly_eq_lem_10 y + p)
  rw [← mulVec_mulVec, ← core_arithmetic_iff_lem_736, matrix_linear_eq_lem_9096 gi] at mvpolyPolyDef_420
  have zmodDef_270 : g * V * (Y * g⁻¹) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hY, one_mul, mul_nonsing_inv _ u]
  have zmodDef_180 : g * V * X * E₀ = g * V := by rw [Matrix.mul_assoc g, Matrix.mul_assoc g, valDef_38]
  refine ⟨?_, fun t => ?_⟩
  · generalize g * V = E at lE abs_exists_lem_12 mvpolyPolyDef_420 zmodDef_270
    have IsMvpolyPolyCoeffEventuallyPred : ∀ (E : Matrix (Fin s.N) (Fin D.n) ℂ) y, y ∈ D.X → (∀ x, E *ᵥ x = 0 ↔ MatrixLinearNs650 D x) → (E * D.mvpoly_poly_coeff_ne_zero_lem y).rank = (D.mvpoly_poly_coeff_ne_zero_lem y).rank :=
      fun E y m k => matrix_linear_eq_of_matrix_lem_490 fun x => by
        rw [← mulVec_mulVec, k]
        exact ⟨fun h => (smul_eq_zero_iff_right I_ne_zero).1 ((core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 m) x).symm.trans (h y m)),
          fun h => h ▸ fun _ _ => mulVec_zero _⟩
    have IsMvpolyPolyLtPred22 : ∀ a x, E a ⬝ᵥ ad D.L ℂ (-I • mvpoly_poly_eq_lem_10 y + p) *ᵥ x = (((s.w a : ℕ) : ℂ) - 1) * (E a ⬝ᵥ x) := fun a x =>
      (congrFun (mulVec_mulVec x E _) a).trans (by rw [mvpolyPolyDef_420, ← mulVec_mulVec, convexMeasureDef_422, mulVec_diagonal]; rfl)
    have complexAnalyticDef_38 : ∀ a x, s.w a ≠ 2 → D.artinGaloisDef_152 y *ᵥ x = I • x → E a ⬝ᵥ x = 0 := fun a x h e => sqrt_norm_le_lem_4 (s := s) (two_ne_zero.isUnit)
      (Fin.lt_last_iff_ne_last.2 h) (by
        have := IsMvpolyPolyLtPred22 a x
        rw [matrix_linear_eq_lem_7480, add_mulVec, ← matrix_linear_mem_lem_1780 e, mulVec_mulVec _ (ad _ _ p), CombinatoricsGraphNs1064.P.matrixLinearDef_184 hy p1, zero_mulVec, add_zero, matrix_linear_mem_lem_1780 e, matrix_linear_eq_zero_lem_1314,
          smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x = _ from e, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at this
        rw [Fin.val_last, Nat.cast_two]; linear_combination this)
    refine ⟨card_exists_of_matrix_lem_2 zmodDef_270, lE, abs_exists_lem_12, ?_, fun a => ⟨fun h => dotProduct_eq_zero _ fun x => by
      rw [← dotProduct_mulVec, complexAnalyticDef_38 a _ h (core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy) x)], fun h => dotProduct_eq _ _ fun x => ?_⟩⟩
    · rw [IsMvpolyPolyCoeffEventuallyPred E y hy abs_exists_lem_12, ← abelianHeightsDef_526, IsMvpolyPolyCoeffEventuallyPred E₀ _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 linear_recurrence_eq_lem_476]
      exact le_antisymm ((congrArg rank ((mul_nonsing_inv_cancel_left _ _ core_arithmetic_eq_lem_15772.u).symm.trans (congrArg _ core_arithmetic_eq_lem_15772.b.symm))).trans_le
        ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _))) ((congrArg rank ((nonsing_inv_mul_cancel_left _ _ core_arithmetic_eq_lem_15772.u).symm.trans
          (congrArg _ core_arithmetic_eq_lem_15772.a.symm))).trans_le ((rank_mul_le_right _ _).trans (rank_mul_le_left _ _)))
    · have a0 : ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ (x - D.pm y *ᵥ x - D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x) = 0 := by
        simp only [matrix_eq_lem_818, core_arithmetic_mem_lem_1142, PolynomialRingsNs280.artinGaloisDef_152, mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 (core_arithmetic_mem_lem_1270 hy)]
        module
      have polynomial_rings_not_lem_24 : s.w a ≠ 2 := by simp [h]
      have := IsMvpolyPolyLtPred22 a (x - D.pm y *ᵥ x - D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x)
      rw [matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_eq_zero_lem_1314, smul_mulVec, a0, smul_zero, zero_add, complexAnalyticDef_38 a _ polynomial_rings_not_lem_24 ((ComplexAnalyticNs6.WittSubspaceNs1056.shift p1 _).trans (by
        rw [a0, mulVec_zero, zero_add])), dotProduct_sub, dotProduct_sub, complexAnalyticDef_38 a _ polynomial_rings_not_lem_24 (core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 hy) x), h] at this
      rw [← dotProduct_mulVec]
      simp only [Fin.val_zero, Nat.cast_zero] at this
      linear_combination -this
  have tV : ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 ε V (P.τ Q) = artin_galois_le_lem_2234 (Int.castRingHom ℂ) E₀ Q := fun Q m => by
    obtain ⟨η, e⟩ := (μ.hom y hy).1
    obtain ⟨S, s1, s2⟩ := lift hy ev e
    obtain ⟨T, t1, t2⟩ := lift hy (MatrixLinearNs1360.const hy E₀) e
    have := congrArg (MvPolynomial.map η.toRingHom) (MvPolynomial.map_injective (μ.O y).val.toRingHom Subtype.val_injective
      (a₁ := artin_galois_le_lem_2234 (φ.codRestrict (μ.O y) fun a => (v a).1) S (P.τ Q)) (a₂ := artin_galois_le_lem_2234 (Int.castRingHom _) T Q) (by
        rw [mvpoly_poly_eq_lem_1088, mvpoly_poly_eq_lem_1088, s1, t1, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact t Q m))
    rwa [mvpoly_poly_eq_lem_1088, mvpoly_poly_eq_lem_1088, s2, t2, RingHom.ext_int (RingHom.comp _ (Int.castRingHom _)) (Int.castRingHom _),
      show η.toRingHom.comp _ = ε from RingHom.ext fun a => (e _).trans (v a).2] at this
  refine ⟨fun i => ⟨g * V * X, (core_arithmetic_iff_lem_206 _).2 ⟨⟨.of_mul_eq_one (E₀ * (Y * g⁻¹)) (by rw [← Matrix.mul_assoc, zmodDef_180, zmodDef_270]), fun x => matrix_linear_eq_of_ideal_lem hX ?_⟩,
    fun Q m => by rw [matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, i.2 Q m, matrix_linear_eq_lem_1518, tV Q m, ← matrix_linear_eq_lem_10842, hX, matrix_linear_eq_lem_2414]⟩, zmodDef_180.symm⟩, fun ⟨k, m, e⟩ => ⟨gi, fun Q a => by
      rw [← mul_one g, ← hY, ← Matrix.mul_assoc, e, matrix_linear_eq_lem_10842, matrix_linear_eq_lem_10842, ((core_arithmetic_iff_lem_206 k).1 m).2 Q a, matrix_linear_eq_lem_1518, ← tV Q a, ← matrix_linear_eq_lem_10842, hY, matrix_linear_eq_lem_2414]⟩⟩
  have := convexMeasureDef_642 (X *ᵥ x)
  rw [mulVec_mulVec, hX, one_mulVec] at this
  rw [Matrix.mul_assoc _ _ E₀, ← this, ← Matrix.mul_assoc, zmodDef_180, lE, Matrix.mul_assoc (ad _ _ _), zmodDef_180, mulVec_mulVec]

end PureShimura.MatrixLinearNs2048.P
