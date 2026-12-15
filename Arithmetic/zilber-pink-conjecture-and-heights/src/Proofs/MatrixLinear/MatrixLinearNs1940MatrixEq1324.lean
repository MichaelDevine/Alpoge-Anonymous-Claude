import Proofs.MatrixLinear.MatrixLinearNs1940MatrixMatrix208
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs1940
open Matrix PureShimura.L
variable {D : PolynomialRingsNs280}

theorem matrix_eq_lem_1324 {n : ℕ} (A : CoreArithmeticNs1920 n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (A *ᵥ a)) = card_iff_lem_18 A *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) := funext fun i => by
  simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct]
theorem matrix_sum_eq_lem_24 (g : IsPolynomialRingsEqPred490 D.n ℤ) : card_iff_lem_18 (ad D.L ℤ g) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 g)) := Matrix.ext fun i j => by
  simp only [ad, RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    Int.cast_id, eq_intCast, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast]
theorem sum_eq_lem_306 (t : IsPolynomialRingsEqPred490 D.n ℝ) : ad D.L ℝ t = ∑ i, t i • card_iff_lem_18 (ad D.L ℤ (Pi.single i 1)) := by
  rw [congrArg (ad D.L ℝ) (pi_eq_sum_univ' t), sum_mem_lem_2116]
  exact Finset.sum_congr rfl fun i _ => by
    rw [matrix_linear_eq_zero_lem_1314, matrix_sum_eq_lem_24, complex_analytic_eq_zero_lem_32]
    exact congrArg (t i • ad D.L ℝ ·) (funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])
theorem matrix_linear_eq_lem_3020 {z : CoreArithmeticNs1920 D.n ℤ} (h : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) (t : IsPolynomialRingsEqPred490 D.n ℝ) :
    card_iff_lem_18 z * ad D.L ℝ t = ad D.L ℝ t * card_iff_lem_18 z := by
  simp only [sum_eq_lem_306 t, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, h]
theorem matrix_linear_eq_lem_2678 {z : CoreArithmeticNs1920 D.n ℝ} (h : ∀ t, z * ad D.L ℝ t = ad D.L ℝ t * z) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    zᵀ * matrixMatrixDef_250 D.L y = matrixMatrixDef_250 D.L y * z := by
  have e : ∀ t, ad D.L ℝ (z *ᵥ t) = z * ad D.L ℝ t := fun t => ext_iff_mulVec.2 fun w => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 t, mulVec_neg]
  have k : zᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * z := mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, e, e, h a, mul_assoc]
  simp only [matrixMatrixDef_250, matrixDef_210, two_smul]
  linear_combination (norm := noncomm_ring) -(2 * (matrix_linear_mem_lem_2370 D.L ℝ * (h y * ad D.L ℝ y + ad D.L ℝ y * h y))) -
    k * (1 + 2 * ad D.L ℝ y ^ 2)
theorem polynomial_rings_eq_lem_6746 {x : IsPolynomialRingsEqPred490 D.n ℝ} (c : D.CombinatoricsGraphNs366 x) (I : Submodule ℤ (IsPolynomialRingsEqPred490 D.n ℤ)) (h1 : ∀ a, CoreArithmeticNs3214 D x (submoduleDef_248 a) → a ∈ I)
    (h2 : ∀ g, ∀ a ∈ I, ad D.L ℤ g *ᵥ a ∈ I) (a : IsPolynomialRingsEqPred490 D.n ℤ) : ∃ t : ℤ, t ≠ 0 ∧ t • a ∈ I := by
  let ι : IsPolynomialRingsEqPred490 D.n ℤ →ₗ[ℤ] IsPolynomialRingsEqPred490 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨V, hV⟩ : ∃ V : MatrixLinearNs1520 D.n, V = Submodule.span ℚ (I.map ι : Set _) := ⟨_, rfl⟩
  have m : ∀ a ∈ I, submoduleDef_248 a ∈ V := fun a k => hV ▸ Submodule.subset_span ⟨a, k, rfl⟩
  have matrix_linear_le_lem_2338 : ∀ (r : ℚ) (w : IsPolynomialRingsEqPred490 D.n ℚ), matrix_linear_prop_of_prime_lem_26 (r • w) = (r : ℝ) • matrix_linear_prop_of_prime_lem_26 w := fun r w => funext fun i => Rat.cast_mul _ _
  have hd : ∀ w, CoreArithmeticNs3214 D x w → w ∈ V := fun w k => by
    obtain ⟨⟨d, d0⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) w
    choose A e using e
    replace e : submoduleDef_248 A = (d : ℚ) • w := funext fun i => (e i).trans (zsmul_eq_mul _ _)
    exact (V.smul_mem_iff (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0))).1 (e ▸ m A (h1 A (by
      rw [CoreArithmeticNs3214, e, matrix_linear_le_lem_2338, mulVec_smul, k, smul_zero])))
  have id : ∀ t, ∀ w ∈ V, ad D.L ℝ t *ᵥ matrix_linear_prop_of_prime_lem_26 w ∈ matrixLinearDef_666 V := fun t w k => by
    rw [hV] at k
    induction k using Submodule.span_induction with
    | mem w k =>
      obtain ⟨a, k, rfl⟩ := k
      rw [sum_eq_lem_306, sum_mulVec]
      refine sum_mem fun i _ => ?_
      rw [smul_mulVec]
      exact (matrixLinearDef_666 V).smul_mem _ ((congrArg (· ∈ matrixLinearDef_666 V) (matrix_eq_lem_1324 _ a)).mp (submodule_iff_lem_144 (m _ (h2 _ a k))))
    | zero => rw [show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
    | add v w _ _ a b => rw [matrix_linear_eq_lem_13676, mulVec_add]; exact add_mem a b
    | smul r w _ a => rw [matrix_linear_le_lem_2338, mulVec_smul]; exact (matrixLinearDef_666 V).smul_mem _ a
  have M := matrix_linear_eq_lem_13516 c.1
  have x1 : x ∈ matrixLinearDef_666 V := matrix_linear_iff_lem_238.2 (fun w k => hd w (submodule_iff_lem_168 c.2 x M.2.2 _ (submodule_iff_lem_144 k))) M.2.2
  have z : ∀ w, (∀ v ∈ V, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = 0) → w = 0 := fun w k => funext fun j => Rat.cast_eq_zero.1 (congrFun
    (complex_analytic_eq_zero_lem_56 ⟨c.1, fun a _ b e => matrix_linear_iff_lem_854.1 (matrix_linear_eq_lem_6016 a b ▸ id _ b e), id x⟩ _ (submodule_iff_lem_144 (hd w (complex_analytic_eq_zero_lem_56 (U := ⊤)
      ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩ _ matrix_linear_mem_lem_2534 fun t _ => by
        rw [matrix_eq_lem_1636, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, neg_neg, complex_analytic_eq_zero_lem_58 k _ (matrix_linear_mem_of_submodule_lem_232 (id t) x x1)]))) (complex_analytic_eq_zero_lem_58 k)) j)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem V (fun w _ => z w) (submoduleDef_248 a)
  rw [← sub_eq_zero.1 (z _ polynomial_rings_eq_lem_4406), hV] at mvpoly_poly_eq_lem_1986
  obtain ⟨⟨t, t0⟩, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ mvpoly_poly_eq_lem_1986
  rw [Submodule.span_eq] at e
  obtain ⟨A, k, e⟩ := e
  exact ⟨t, nonZeroDivisors.ne_zero t0, (show A = t • a from funext fun i => Int.cast_injective (α := ℚ)
    ((congrFun e i).trans (congrFun (ι.map_smul t a) i).symm)) ▸ k⟩

theorem matrix_linear_exists_lem_584 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (m0 : MatrixLinearNs14) (abs_exists_lem_148 : PolynomialRingsNs1684) (pc : TensorLiouvilleNs122) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (abs_subset_lem : F.IsAbsMemPred16) : IsMatrixLinearLtPred := by
  intro D C σ y y' u h z hz N p
  have h_step_hyp_32262 : ∀ σ x x' v a, C.SchemesCurvesNs244 σ x x' v → CoreArithmeticNs3214 D x (submoduleDef_248 a) → ∃ a', CoreArithmeticNs3214 D x' (submoduleDef_248 a') ∧
      ∀ N, 0 < N → matrixMatrixDef_208 N (v N) *ᵥ coeffDef_70 N a = coeffDef_70 N a' := fun σ x x' v a k H => by
    obtain ⟨v', w, -⟩ := (m0 D (matrixLinearDef_1564 C) σ x x' v k).1
    obtain ⟨a', H', l⟩ := matrix_linear_eq_lem_1488 D (matrixLinearDef_1564 C) σ x x' v _ (pc D D C C) k H
    obtain ⟨a', rfl, e⟩ := ((abs_exists_lem_148 D v v' w).1 _ _ l).2.2.2.2.2 a rfl
    exact ⟨a', H', fun N p => zmod_eq_zero_lem_62.symm.trans (zmod_iff_lem_90.1 (e N p))⟩
  obtain ⟨x, -, c⟩ := closure_nonempty_iff.1 ⟨y, (abs_subset_lem D).2.2 ⊤ y ⟨(C.wf _ _ _ _ h).1, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩
  have q : 0 < 3 * N := by omega
  obtain ⟨x', v, k, e⟩ := (matrixLinearDef_1564 C).tot _ σ y y' u q (dvd_mul_right _ _) h x c.1
  obtain ⟨v', w, k', -⟩ := (m0 D (matrixLinearDef_1564 C) σ x x' v k).1
  have core_arithmetic_le_lem_4728 := fun N p => matrix_zmod_iff_lem_18.1 (w.inv N p).1
  have core_arithmetic_le_lem_2850 := fun N p => matrix_zmod_iff_lem_18.1 (w.inv N p).2
  simp only [map_mul, map_one] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  have st : ∀ z ∈ {z : CoreArithmeticNs1920 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, (card_iff_lem_18 z)ᵀ * matrixMatrixDef_250 D.L x = matrixMatrixDef_250 D.L x * card_iff_lem_18 z ∧
      ∃ z' ∈ {z : CoreArithmeticNs1920 D.n ℤ | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z}, MatrixLinearNs942 v' z z' := fun z hz => by
    have cm : ∀ N, 0 < N → ∀ g, matrixMatrixDef_208 N (v' N * z * v N) * matrixMatrixDef_208 N (ad D.L ℤ g) = matrixMatrixDef_208 N (ad D.L ℤ g) * matrixMatrixDef_208 N (v' N * z * v N) :=
      fun N p g => by
        have a := matrix_zmod_iff_lem_18.1 (w.matrix_linear_le_of_matrix_lem_2 N p g).1
        have b := congrArg (matrixMatrixDef_208 N) (hz (v N *ᵥ g))
        have mvpolyPolyDef_950 := core_arithmetic_le_lem_4728 N p
        have core_arithmetic_eq_lem_9840 := core_arithmetic_le_lem_2850 N p
        simp only [map_mul] at a b ⊢
        generalize matrixMatrixDef_208 N (v N) = V, matrixMatrixDef_208 N (v' N) = V', matrixMatrixDef_208 N z = Z, matrixMatrixDef_208 N (ad D.L ℤ g) = G,
          matrixMatrixDef_208 N (ad D.L ℤ (v N *ᵥ g)) = G' at a b mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⊢
        linear_combination (norm := noncomm_ring) V' * Z * a + V' * b * V - V' * G' * core_arithmetic_eq_lem_9840 * Z * V - V' * a * V' * Z * V +
          mvpolyPolyDef_950 * G * V' * Z * V
    let I : Submodule ℤ (IsPolynomialRingsEqPred490 D.n ℤ) := AddSubgroup.toIntSubmodule
      { carrier := {a | ∃ b, ∀ N, 0 < N → matrixMatrixDef_208 N (v' N * z * v N) *ᵥ coeffDef_70 N a = coeffDef_70 N b}
        add_mem' := fun ⟨a, s⟩ ⟨b, t⟩ => ⟨a + b, fun N p => by rw [map_add, map_add, mulVec_add, s N p, t N p]⟩
        zero_mem' := ⟨0, fun N p => by rw [map_zero, mulVec_zero]⟩
        neg_mem' := fun ⟨a, s⟩ => ⟨-a, fun N p => by rw [map_neg, map_neg, mulVec_neg, s N p]⟩ }
    have s : ∀ i j, ∃ c, ∀ N : ℕ, 0 < N → (N : ℤ) ∣ (v' N * z * v N) i j - c := fun i j => by
      obtain ⟨t, t0, b, hb⟩ := polynomial_rings_eq_lem_6746 c I (fun a H => by
        obtain ⟨a', H', s⟩ := h_step_hyp_32262 _ _ _ _ a k H
        obtain ⟨b, -, t⟩ := h_step_hyp_32262 _ _ _ _ (z *ᵥ a') k' (by
          rw [CoreArithmeticNs3214, matrix_eq_lem_1324, mulVec_mulVec, ← matrix_linear_eq_lem_3020 hz, ← mulVec_mulVec, H', mulVec_zero])
        exact ⟨b, fun N p => by rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, s N p, ← t N p, zmod_eq_zero_lem_62]⟩)
        (fun g a ⟨b, s⟩ => ⟨ad D.L ℤ g *ᵥ b, fun N p => by
          rw [zmod_eq_zero_lem_62, zmod_eq_zero_lem_62, mulVec_mulVec, cm N p, ← mulVec_mulVec, s N p]⟩) (Pi.single j 1)
      exact (IsAbsExistsPred10 (f := fun N => (v' N * z * v N) i j) (c := b i) (fun N N' p d => (matrix_zmod_iff_lem_18.2 (by
        simp only [map_mul, matrix_zmod_iff_lem_18.1 (w.core_arithmetic_ne_zero_lem_468 N N' p d).1, matrix_zmod_iff_lem_18.1 (w.core_arithmetic_ne_zero_lem_468 N N' p d).2]) :
          MatrixLinearNs774 N (v' N * z * v N) (v' N' * z * v N')) i j) t0 fun N p => by
            have := zmod_iff_lem_90.2 (zmod_eq_zero_lem_62.trans (hb N p)) i
            rwa [mulVec_smul, mulVec_single_one] at this).imp fun _ => And.right
    choose z' s using s
    replace s : ∀ N, 0 < N → matrixMatrixDef_208 N (v' N * z * v N) = matrixMatrixDef_208 N (of z') := fun N p => matrix_zmod_iff_lem_18.1 fun i j => s i j N p
    exact ⟨matrix_linear_eq_lem_2678 (matrix_linear_eq_lem_3020 hz) x, of z', fun g => matrix_exists_lem_316 fun N p => by rw [map_mul, map_mul, ← s N p, cm N p],
      fun N p => by rw [← s N p, map_mul, map_mul, mul_assoc _ (matrixMatrixDef_208 N (v N)), core_arithmetic_le_lem_2850 N p, mul_one]⟩
  obtain ⟨z', -, r⟩ := (st z hz).2
  obtain rfl := artin_galois_eq_lem_9588 linear_recurrence_eq_lem_228 (matrix_linear_eq_lem_5762 (connectedComponentIn_subset _ _ c.1)) (fun N N' p d => (w.core_arithmetic_ne_zero_lem_468 N N' p d).2)
    (fun N p => (w.inv N p).1) (C.wf _ _ _ _ k').2.2.1 _ st z hz z' r
  have d := dvd_mul_left N 3
  rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_zmod_iff_lem_18.1 ((C.wf _ _ _ _ h).2.2.2.1 N _ q d),
    ← matrix_zmod_iff_lem_18.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (e i j), ← matrix_zmod_iff_lem_18.1 (w.core_arithmetic_ne_zero_lem_468 N _ q d).1]
  linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_2850 N p * matrixMatrixDef_208 N z' * matrixMatrixDef_208 N (v N) - matrixMatrixDef_208 N (v N) * r N p * matrixMatrixDef_208 N (v N) -
    matrixMatrixDef_208 N (v N) * matrixMatrixDef_208 N z' * core_arithmetic_le_lem_4728 N p

end PureShimura.MatrixLinearNs806.MatrixLinearNs1940
