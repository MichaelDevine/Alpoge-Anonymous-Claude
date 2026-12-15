import Proofs.LinearRecurrence.CoreArithmeticNs2332MatrixDetEq
import Proofs.PolynomialRings.PolynomialRingsNs2178MvpolyPolyAbs
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker IsDiffAbsExistsPred IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (computable_eq_lem_48 E mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_268 combinatorics_graph_eq_lem_684 det_eq_lem_216 combinatorics_graph_exists_lem_284 det_eq_lem_310 matrix_eq_lem_1016)
open scoped ComplexOrder

theorem small {β : ℂ} (i : IsIntegral ℤ β) (h : ∀ σ : ℂ ≃+* ℂ, ‖σ β‖ < 1) : β = 0 := by
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have r : ∀ b, b ∈ ((minpoly ℤ β).map (algebraMap ℤ ℂ)).roots ↔ Polynomial.aeval b (minpoly ℤ β) = 0 := fun b => by
    rw [Polynomial.mem_roots m.ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  obtain ⟨t, e⟩ := Multiset.exists_cons_of_mem ((r β).2 (minpoly.aeval ℤ β))
  have k := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic m)
  have l : ‖t.prod‖ ≤ 1 := Multiset.prod_induction (‖·‖ ≤ 1) t (fun a b p q => (norm_mul a b).trans_le (mul_le_one₀ p (norm_nonneg _) q))
    norm_one.le fun b hb => by
      obtain ⟨s, rfl⟩ := PureShimura.H.PolynomialRingsNs2178.polynomial_rings_eq_of_poly_lem_24 i ((r b).1 (e ▸ Multiset.mem_cons_of_mem hb))
      simpa using (h s.symm).le
  rw [e, Multiset.prod_cons, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Polynomial.coeff_map, eq_intCast,
    norm_intCast] at k
  have z : (minpoly ℤ β).coeff 0 = 0 := Int.abs_lt_one_iff.1 (by
    exact_mod_cast k.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (h (.refl ℂ))))
  obtain ⟨s, e⟩ := PureShimura.H.PolynomialRingsNs2178.polynomial_rings_eq_of_poly_lem_24 i (b := 0) (by rw [← Polynomial.coeff_zero_eq_aeval_zero', z, map_zero])
  rw [← e, map_zero]
theorem schemes_curves_le_lem_292 {n : ℕ} {P A A' : CoreArithmeticNs1920 n ℂ} (p : P * P = P) (a : P * A * P = A * P) (d : (computable_eq_lem_48 P A).det = 1) (e : A' * A = 1) :
    P * A' * P = A' * P := by
  have k : A' * P = P * (computable_eq_lem_48 P A)⁻¹ := by
    have := congrArg (A' * P * ·) (mul_nonsing_inv (computable_eq_lem_48 P A) (d ▸ isUnit_one))
    simp only [← mul_assoc, mul_one] at this
    rw [← this, mul_assoc A', computable_eq_lem_48, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, p, a, mul_one, sub_self, add_zero, ← mul_assoc, e, one_mul]
  rw [mul_assoc, k, ← mul_assoc, p]
theorem proj {n : ℕ} (V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)) : ∃ P : CoreArithmeticNs1920 n ℂ, (∀ v, P *ᵥ v = v ↔ v ∈ V) ∧
    ∀ T : CoreArithmeticNs1920 n ℂ, (∀ v ∈ V, T *ᵥ v ∈ V) → P * T * P = T * P := by
  obtain ⟨r, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have a : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v ∈ V := fun v => by rw [LinearMap.toMatrix'_mulVec]; exact (r v).2
  have b : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ r) *ᵥ v = v := fun v m => by
    rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨v, m⟩)
  exact ⟨_, fun v => ⟨fun k => k ▸ a v, b v⟩, fun T t => mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b _ (t _ (a v))])⟩

variable {H D : PolynomialRingsNs280} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℝ} {x y : IsPolynomialRingsEqPred490 H.n ℝ} {a b : ℕ} {c : CoreArithmeticNs1920 D.n ℝ} {g' : CoreArithmeticNs1920 H.n ℝ} {γ : matrixLinearDef_768 D.n}
theorem det_norm_ne_zero_lem_6 (r : CoreArithmeticNs1730 D c) : MatrixLinearNs2500 D D c 0 1 := ⟨fun x => (r.1.2 x).symm, by rw [sum_eq_zero_lem_176, zero_mul], fun y m => by simpa using r.2 y m,
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det c).2 r.1.1), by rw [one_smul, (core_arithmetic_eq_lem_15496 r).matrix_linear_mem_lem_2370]⟩
theorem tensor_liouville_prop_lem_2 (r : CoreArithmeticNs1730 D c) (f : c *ᵥ D.y₀ = D.y₀) {μ : ℂ} {v : IsPolynomialRingsEqPred490 D.n ℂ} (v0 : v ≠ 0) (e : c.map ofReal *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have p := (artin_galois_lt_lem_414 (show (D.exp_norm_exists_lem_6 D.y₀).PosDef from D.mem.2)).dotProduct_mulVec_pos v0
  have k : cᵀ * D.exp_norm_exists_lem_6 D.y₀ * c = D.exp_norm_exists_lem_6 D.y₀ := by
    have := CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 r.1 D.y₀
    rw [f] at this
    rw [this, ← mul_assoc, ← transpose_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ r.1.1, nonsing_inv_mul _ r.1.1, transpose_one,
      one_mul, ← this]
  have t : star (μ • v) ⬝ᵥ (D.exp_norm_exists_lem_6 D.y₀).map ofReal *ᵥ μ • v = star v ⬝ᵥ (D.exp_norm_exists_lem_6 D.y₀).map ofReal *ᵥ v := by
    rw [← e, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show (c.map ofReal)ᴴ = cᵀ.map ofReal from
      Matrix.ext fun _ _ => conj_ofReal _, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, k]
  rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul, mul_eq_right₀ p.ne'] at t
  have := congrArg norm t
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg μ]
theorem primeCardDef (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ B : CoreArithmeticNs1920 D.n ℤ, γ.1 = 1 + (3 : ℤ) • B := by
  choose B e using (((card_abs_eq_lem_4 D 3).1 γ).1 m).2
  exact ⟨of B, eq_add_of_sub_eq' (Matrix.ext fun i j => (e i j).trans (by simp))⟩
theorem IsSuppProdMemPred {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : MatrixLinearNs2500 H D φ z q) (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) : ∃ u ∈ H.IsNormAbsExistsPred8, (fun y => (u y)⁻¹) ∈ H.IsNormAbsExistsPred8 ∧
    ∀ x ∈ H.X, u x ≠ 0 ∧ ‖u x‖ ^ 2 * matrixMatrixDef_4 (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) (φ *ᵥ x + z) = matrixMatrixDef_4 D (φ *ᵥ x + z) ∧ ∀ g y, MatrixLinearNs34 D g →
      IsTensorLiouvilleMemPred2 D g (φ *ᵥ x + z) (φ *ᵥ y + z) → u y * D.detDef_26 g (φ *ᵥ x + z) = (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)).detDef_26 g (φ *ᵥ x + z) * u x := by
  obtain ⟨G, G', r, r', e, f⟩ := combinatorics_graph_exists_lem_284 (h.mem _ mvpoly_poly_coeff_le_lem_62)
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ (φ *ᵥ H.y₀ + z) := by rw [← f, i.symm.core_arithmetic_mem_lem_6]
  have j : ∀ M x, (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)).detDef_26 M x = D.detDef_26 (i.val_lt_lem_128 M) (G' *ᵥ x) := fun M x =>
    (i.detDef_26 (m := CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 (h.mem _ mvpoly_poly_coeff_le_lem_62)) (m' := D.mem) f' M x).symm
  have j' : ∀ x, tensorKronecker D (G' *ᵥ x) = i.val_lt_lem_128 (tensorKronecker (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) x) := i.tensorKronecker (m := CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 (h.mem _ mvpoly_poly_coeff_le_lem_62)) (m' := D.mem) f'
  have o : ∀ x ∈ D.X, ∀ M, (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)).detDef_26 M x * IsCardProdExistsPred12 D G' x = D.detDef_26 (G'.map ofReal * M) x := fun x m M => by
    rw [j, ← core_arithmetic_mem_lem_210 r' m, i.core_arithmetic_eq_lem_9248, mul_assoc, matrix_eq_lem_1016 e, mul_one]
  have matrix_linear_le_lem_2040 : ∀ x ∈ D.X, (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)).detDef_26 (G.map ofReal) x * IsCardProdExistsPred12 D G' x = 1 := fun x m => by
    rw [o x m, i.mvpoly_poly_eq_lem_1066, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn m]
  refine ⟨fun y => IsCardProdExistsPred12 D G' (φ *ᵥ y + z), h.IsNormAbsExistsPred8 k (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (G'.map ofReal)), CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202
    (h.IsCoreArithmeticEqPred2272.IsNormAbsExistsPred8 k (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) cn (G.map ofReal)))
    fun y m => inv_eq_of_mul_eq_one_left (matrix_linear_le_lem_2040 _ (h.mem y m)), fun x m => ⟨right_ne_zero_of_mul_eq_one (matrix_linear_le_lem_2040 _ (h.mem x m)), ?_,
      fun g y p t => ?_⟩⟩
  · rw [← matrix_norm_eq_lem_10 r' (h.mem x m), CombinatoricsGraphNs1064.matrixMatrixDef_4, CombinatoricsGraphNs1064.matrixMatrixDef_4, j, j']
  · rw [o _ (h.mem x m), ((cn D).1 _ p _ (h.mem x m) _ t).2.1]
    rfl
theorem matrix_linear_eventually_lem_106 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} (h : MatrixLinearNs2500 H D (submoduleMatrixMatrixDef_2 φ) z q) (cn : IsDiffAbsExistsPred) (bs : D.y₀ = submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) (matrixLinearDef_184 : b * q = a)
    (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m' : g' ∈ CoreArithmeticNs4008 H) (i : artinGaloisDef_1108 ℝ γ * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * g' ∧ artinGaloisDef_1108 ℝ γ *ᵥ z = z) {n : ℕ} (l : D.n ≤ n) (hy : y ∈ H.X) :
    IsCardProdExistsPred12 D (artinGaloisDef_1108 ℝ γ) (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) ^ (b * n.factorial) = IsCardProdExistsPred12 H g' y ^ (a * n.factorial) := by
  classical
  obtain ⟨g, L⟩ := h.lift cn bs matrixLinearDef_184 m'
  obtain ⟨B, hB⟩ := primeCardDef m
  have u := L.mvpoly_poly_tot_deg_exists_lem_18.1.1.1
  have r := det_eq_lem_216 (det_eq_lem_310 (((card_abs_eq_lem_4 D 3).1 γ).1 m).1) (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 L.mvpoly_poly_tot_deg_exists_lem_18.1)
  have c1 : artinGaloisDef_1108 ℝ γ * g⁻¹ * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * (1 : CoreArithmeticNs1920 H.n ℝ) ∧ (artinGaloisDef_1108 ℝ γ * g⁻¹) *ᵥ z = z := ⟨mul_nonsing_inv g' L.mvpoly_poly_tot_deg_exists_lem_18.2.1.1 ▸
    linear_recurrence_eq_lem_226 i.1 (linear_recurrence_eq_lem_862 L.IsSumEqZeroPred24.1 u L.mvpoly_poly_tot_deg_exists_lem_18.2.1.1), by rw [← L.IsSumEqZeroPred24.2, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ u, i.2, L.IsSumEqZeroPred24.2]⟩
  have c0 := nonsing_inv_mul_cancel_right g (artinGaloisDef_1108 ℝ γ) u
  have combinatoricsGraphDef_290 := matrix_eq_lem_2202 (artinGaloisDef_1108 ℝ γ) g⁻¹
  generalize artinGaloisDef_1108 ℝ γ * g⁻¹ = c at r c1 c0 combinatoricsGraphDef_290
  have c2 : c *ᵥ D.y₀ = D.y₀ := by rw [bs, complexAnalyticDef_112 c1, one_mulVec]
  have matrix_linear_eq_lem_12938 : ∀ Z, c.map ofReal *ᵥ (submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ Z = (submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ Z := fun Z => by
    rw [mulVec_mulVec, ← matrix_eq_lem_2202, c1.1, Matrix.mul_one]
  have combinatoricsGraphDef_634 := (congrArg (Matrix.map · ofReal) c0).symm.trans (matrix_eq_lem_2202 c g)
  generalize hG : (artinGaloisDef_1108 ℝ γ).map ofReal = G at combinatoricsGraphDef_634 combinatoricsGraphDef_290
  have coreArithmeticDef_2204 : G = 1 + (3 : ℂ) • B.map (Int.castRingHom ℂ) := hG ▸ Matrix.ext fun i j => by simp [artinGaloisDef_1108, hB, one_apply, apply_ite, -zsmul_eq_mul]
  have d1 : ∀ P, MatrixLinearNs1204 D ((submoduleMatrixMatrixDef_2 φ).map ofReal) P → P * G * P = G * P → ‖(computable_eq_lem_48 P G).det‖ = 1 := fun P p s => by
    have t := schemes_curves_le_lem_292 p.1 (L.st P p).1 (L.st P p).2 (matrix_eq_lem_1016 (nonsing_inv_mul g u))
    rw [combinatoricsGraphDef_634, matrix_det_eq_lem_154 p.1 (L.st P p).1, (L.st P p).2, mul_one, ← mem_sphere_zero_iff_norm]
    exact zmod_eq_lem_932 (Submonoid.unitSphere ℂ) p.1 (by rw [combinatoricsGraphDef_290, mul_assoc, mul_assoc, ← t]; simp only [← mul_assoc, s])
      fun μ v v0 e => mem_sphere_zero_iff_norm.2 (tensor_liouville_prop_lem_2 r c2 v0 e)
  have d2 : ∀ P, MatrixLinearNs1204 D ((submoduleMatrixMatrixDef_2 φ).map ofReal) P → P * G * P = G * P → (computable_eq_lem_48 P G).det = 1 := fun P p s => by
    obtain ⟨β, i, e⟩ := zmod_eq_lem_932
      { carrier := {μ | ∃ β, IsIntegral ℤ β ∧ μ = 1 + 3 * β}
        one_mem' := ⟨0, isIntegral_zero, by ring⟩
        mul_mem' := fun ⟨β, i, e⟩ ⟨β', i', e'⟩ => ⟨_, (i.add i').add ((i.mul i').nsmul 3), by rw [e, e']; ring⟩ } p.1 s
      fun μ v v0 e => ⟨(μ - 1) / 3, ⟨_, B.charpoly_monic, by
        have := matrix_linear_exists_of_poly_lem.2 ⟨v, v0, show B.map (Int.castRingHom ℂ) *ᵥ v = ((μ - 1) / 3) • v by
          rw [coreArithmeticDef_2204, add_mulVec, one_mulVec, smul_mulVec] at e
          linear_combination (norm := module) (3⁻¹ : ℂ) • e⟩
        rw [charpoly_map] at this
        exact (Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots this)⟩, by ring⟩
    rw [e, small i fun σ => ?_, mul_zero, add_zero]
    have s1 : σ.mapMatrix G = G := hG ▸ Matrix.ext fun i j => by simp [artinGaloisDef_1108]
    have := d1 (σ.mapMatrix P) ⟨by rw [← map_mul, p.1], fun Z => by
      have t : σ.mapMatrix (ad D.L ℂ ((submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ (σ.symm ∘ Z))) = ad D.L ℂ ((submoduleMatrixMatrixDef_2 φ).map ofReal *ᵥ Z) :=
        Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, mulVec, dotProduct, submoduleMatrixMatrixDef_2]
      rw [← t, ← map_mul, ← map_mul, p.2, map_mul]⟩ (by rw [← s1, ← map_mul, ← map_mul, s, map_mul])
    rw [← s1, computable_eq_lem_48, ← map_one σ.mapMatrix, ← map_mul, ← map_mul, ← map_sub, ← map_add, ← RingEquiv.map_det, ← computable_eq_lem_48, e, map_add, map_one,
      map_mul, map_ofNat] at this
    have t := norm_sub_le (1 + 3 * σ β) 1
    rw [this, add_sub_cancel_left, norm_mul, norm_one, Complex.norm_ofNat] at t
    linarith
  have d3 : (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (c.map ofReal)).det ^ n.factorial = 1 :=
    zmod_eq_lem_932 (MonoidHom.mker (powMonoidHom n.factorial)) (CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62) (by
      have := (det_norm_ne_zero_lem_6 r).mvpoly_poly_coeff_ne_zero_lem D.y₀
      rw [add_zero, c2] at this
      rw [this, mul_assoc, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]) fun μ v v0 e => by
      obtain ⟨P, p1, p2⟩ := proj (LinearMap.eqLocus (c.map ofReal).mulVecLin (μ • LinearMap.id))
      replace p2 : ∀ T, T * c.map ofReal = c.map ofReal * T → P * T * P = T * P := fun T t => p2 T fun w (k : _ = μ • w) =>
        show c.map ofReal *ᵥ T *ᵥ w = μ • T *ᵥ w by rw [← matrix_linear_eq_zero_lem_964 t, ← mulVec_smul, ← k]; rfl
      have p : MatrixLinearNs1204 D ((submoduleMatrixMatrixDef_2 φ).map ofReal) P := ⟨by simpa using p2 1, fun Z => p2 _ (by rw [← ((det_norm_ne_zero_lem_6 r).matrix_linear_eq_zero_lem_692 _).1, matrix_linear_eq_lem_12938])⟩
      have s := p2 _ rfl
      have t := d2 P p (by rw [combinatoricsGraphDef_634, mul_assoc, mul_assoc, ← (L.st P p).1]; simp only [← mul_assoc, s])
      rw [combinatoricsGraphDef_634, matrix_det_eq_lem_154 p.1 (L.st P p).1, (L.st P p).2, mul_one, det_eq_prod_roots_charpoly, Multiset.prod_eq_pow_single μ
        fun ν d k => (linear_recurrence_exists_lem_74 p.1 s k).resolve_right fun ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ => d (smul_left_injective ℂ polynomial_rings_lt_lem_158 (complexAnalyticDef_38.symm.trans ((p1 w).1 abelianHeightsDef_260)))] at t
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (Multiset.count_pos.2 (matrix_linear_exists_of_poly_lem.2 ⟨v, v0, show computable_eq_lem_48 P (c.map ofReal) *ᵥ v = μ • v by
        rw [computable_eq_lem_48, s, add_mulVec, sub_mulVec, ← mulVec_mulVec, (p1 v).2 e, one_mulVec, sub_self, add_zero, e]⟩))
        ((Multiset.count_le_card _ _).trans ((Polynomial.card_roots' _).trans (by simpa using l)))
      exact show μ ^ _ = 1 by rw [hk, pow_mul, t, one_pow]
  have core_arithmetic_le_lem_1694 := L.mvpoly_poly_tot_deg_exists_lem_18.2.2 y hy
  rw [IsCardProdExistsPred12, hG, combinatoricsGraphDef_634, core_arithmetic_mem_lem_210 L.mvpoly_poly_tot_deg_exists_lem_18.1 (h.mem y hy), mul_pow, pow_mul (IsCardProdExistsPred12 _ _ _), L.j y hy, ← pow_mul, complexAnalyticDef_112 L.IsSumEqZeroPred24, CombinatoricsGraphNs1064.P.det_norm_eq_lem_22,
    CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_5366 (N := c.map ofReal) (by
      have := (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 (h.mem _ core_arithmetic_le_lem_1694)).2.2
      rw [E, congrArg D.co bs, h.co mvpoly_poly_coeff_le_lem_62 core_arithmetic_le_lem_1694] at this ⊢
      rw [← (det_norm_ne_zero_lem_6 r).e2, matrix_linear_eq_lem_12938, ← mul_assoc, this]), pow_mul', d3, one_pow, one_mul]
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
