import Proofs.CoreArithmetic.MatrixLinearNs1352MatrixEqZero
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
open Matrix MvPowerSeries CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A : Type} [CommRing A]

theorem core_arithmetic_eq_of_abs_lem_32 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : IsPolynomialRingsEqPred490 n A) :
    ad H.L A (logSumDef_26 p H μ A *ᵥ x) * logSumDef_26 p H μ A = (p : A) • logSumDef_26 p H μ A * ad H.L A x := by
  rw [logSumDef_26, ← diagonal_smul]
  refine (convexMeasureDef_422 (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem core_arithmetic_eq_of_abs_lem_56 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : IsPolynomialRingsEqPred490 n A) :
    coeffDef_30 p H μ A * ad H.L A (logSumDef_26 p H μ A *ᵥ x) = (p : A) • ad H.L A x * coeffDef_30 p H μ A := by
  ext i j
  simp only [coeffDef_30, logSumDef_26, mul_diagonal, diagonal_mul, matrix_sum_eq_lem_22, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.matrixLinearDef_1292 q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem core_arithmetic_eq_zero_lem_674 (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem polynomial_rings_exists_lem_76 (G : ArtinGaloisNs636 H μ A) (d : Derivation ℤ A A) {Z : IsPolynomialRingsEqPred490 n A} (a : AbelianHeightsNs112 H μ Λ Z) (b : AbelianHeightsNs112 H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.IsCoreArithmeticEqPred2
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.IsCoreArithmeticEqPred2, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.matrix_linear_eq_lem_4996 (L := H.L) Z (d ∘ Z)
  rw [G.matrixLinearDef_184 a b, L.sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at h2
  rw [h1, matrix_eq_zero_lem_228, ideal_mem_lem_190, ← h2, ← two_smul A, smul_smul, G.IsCoreArithmeticEqPred2, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.det_eq_lem_342 a a b, smul_zero, add_zero]
theorem ideal_ne_zero_lem_8 (d : MatrixLinearRingNs4 A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [convex_measure_eq_lem_918, core_arithmetic_eq_lem_1246, h0, h1]; ring
theorem core_arithmetic_mem_lem_602 {I : Ideal A} {v : IsPolynomialRingsEqPred490 n A} (M : CoreArithmeticNs1920 n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem core_arithmetic_eq_lem_15526 : IsBijExistsPred := fun n l H s => (IsMatrixLinearPropPred s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (core_arithmetic_eq_lem_3080 p m A φ₀ hp h1 h2).1
  have G : ArtinGaloisNs636 H μ (MatrixLinearNs1250 m A) := (hc.2 p μ hp cp w).2 _ _ (IsWittSubspaceLtPred2 h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have linearRecurrenceDef_38 : IsAdicComplete (IsIdealCoeffSumIffPred (Fin m) A) (MatrixLinearNs1250 m A) := inferInstance
  have h_le_hyp_14828 : ∀ i, (X i ^ (r + 1) : MatrixLinearNs1250 m A) ∈ IsIdealCoeffSumIffPred (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (mvpoly_poly_mem_lem_184 i) _ r.succ_pos
  have dX : ∀ i j, matrix_eq_lem_36 i (X j : MatrixLinearNs1250 m A) = if i = j then 1 else 0 := fun i j => by
    rw [show matrix_eq_lem_36 i (X j : MatrixLinearNs1250 m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have polynomial_rings_eq_lem_3844 : ∀ i j, matrix_eq_lem_36 i (φ (X j)) = if i = j then ((r + 2 : ℕ) : MatrixLinearNs1250 m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, core_arithmetic_eq_lem_1246, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have h_diff_hyp_18 : ∀ i f, matrix_eq_lem_36 i (φ f) = ((r + 2 : ℕ) : MatrixLinearNs1250 m A) * X i ^ (r + 1) * φ (matrix_eq_lem_36 i f) := fun i f => by
    rw [sum_eq_lem_1456 h hp _ (deriv_prime_eq_zero_lem_2 i)]; simp only [polynomial_rings_eq_lem_3844, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → IsPolynomialRingsEqPred490 n (MatrixLinearNs1250 m A) := fun i => Pi.single (e i).1 1
  have IsSubmoduleAbsExistsPred58 : ∀ i, AbelianHeightsNs112 H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, matrix_eq_lem_36 i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (matrix_eq_lem_36 i), core_arithmetic_eq_zero_lem_642]
  let Z : IsPolynomialRingsEqPred490 n (MatrixLinearNs1250 m A) := ∑ i, (X i : MatrixLinearNs1250 m A) • u i
  have h_step_hyp_60890 : AbelianHeightsNs112 H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact IsSubmoduleAbsExistsPred58 i c (right_ne_zero_of_mul y)
  have derivDef_74 : ∀ i, matrix_eq_lem_36 i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, convex_measure_eq_lem_918]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have complex_analytic_eq_lem_432 : IsArtinGaloisNeZeroPred6 H Λ g := hg ▸ linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 a₀ C) (G.linear_recurrence_eq_lem_116 h_step_hyp_60890)
  have dg : ∀ i, g.map (matrix_eq_lem_36 i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, matrix_eq_zero_lem_228, polynomial_rings_exists_lem_76 G _ h_step_hyp_60890 (derivDef_74 i ▸ IsSubmoduleAbsExistsPred58 i), derivDef_74, show (g₀.map C).map (matrix_eq_lem_36 i) = 0 from Matrix.ext fun _ _ => deriv_prime_eq_zero_lem_2 i _,
      zero_mul, zero_add, mul_assoc]
  set Q := logSumDef_26 (r + 2) H μ (MatrixLinearNs1250 m A) with hQ
  choose B hB using fun i => polynomial_rings_exists_lem_834 linearRecurrenceDef_38 (fun v => (X i ^ (r + 1) : MatrixLinearNs1250 m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact matrix_linear_mem_lem_1880 (h_le_hyp_14828 i) (core_arithmetic_mem_lem_602 _ _ fun j _ => by simpa using ideal_sum_eq_zero_lem h hp (z j))
  have matrix_linear_eq_of_cont_lem_18 : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : MatrixLinearNs1250 m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 complex_analytic_eq_lem_432)]
  refine ⟨m, ⟨X, matrix_eq_lem_36, B, φ, coeffDef_30 _ H μ _ * g⟩, ⟨⟨IsWittSubspaceLtPred2 h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI polynomial_rings_eq_lem_4420 x τ hτ => measurableDef_2 hp h2 h3.2 hI polynomial_rings_eq_lem_4420 x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, complex_analytic_eq_lem_432, rfl⟩, h, fun i => ⟨rfl, deriv_prime_eq_zero_lem_2 i⟩, ?_⟩
  · refine witt_subspace_eq_zero_lem_8 linearRecurrenceDef_38 fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (IsSubmoduleAbsExistsPred58 i c y).2, sub_zero]
      refine matrix_linear_mem_lem_1880 (h_le_hyp_14828 i) (core_arithmetic_mem_lem_602 _ _ fun j y => ideal_sum_eq_zero_lem h hp (ih j fun y' => z ?_))
      rw [hQ, logSumDef_26, mul_diagonal] at y
      simpa using add_mem ((linear_recurrence_eq_lem_872 complex_analytic_eq_lem_432).2 c j (left_ne_zero_of_mul y)) y'
  · show matrix_eq_lem_36 i (B j c) - matrix_eq_lem_36 j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases mvpolyPolyAbsDef_78 : i = j
    · subst mvpolyPolyAbsDef_78
      have := congrFun (L.matrix_eq_lem_1910 (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.IsCoreArithmeticEqPred2]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : MatrixLinearNs1250 m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + matrix_eq_lem_36 i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : MatrixLinearNs1250 m A) : MatrixLinearNs1250 m A) • Q *ᵥ (φ ∘ matrix_eq_lem_36 i ∘ B j) := fun i j mvpolyPolyAbsDef_78 => by
      have := congrArg (matrix_eq_lem_36 i ∘ ·) (matrix_linear_eq_of_cont_lem_18 j)
      simp only [← mulVec_smul, cont_has_deriv_eventually_lem] at this
      rw [dg, show Q.map (matrix_eq_lem_36 i) = 0 from core_arithmetic_eq_zero_lem_674 _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.matrixLinearDef_184 (IsSubmoduleAbsExistsPred58 i) (IsSubmoduleAbsExistsPred58 j), zero_add] at this
      rwa [show matrix_eq_lem_36 i ∘ (u j + B j) = matrix_eq_lem_36 i ∘ B j from funext fun c => by simp [du],
        show matrix_eq_lem_36 i ∘ ((X j ^ (r + 1) : MatrixLinearNs1250 m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : MatrixLinearNs1250 m A) : MatrixLinearNs1250 m A) • φ ∘ matrix_eq_lem_36 i ∘ B j
          from funext fun c => ideal_ne_zero_lem_8 (matrix_eq_lem_36 i) (r + 1) ((dX i j).trans (if_neg mvpolyPolyAbsDef_78)) (h_diff_hyp_18 i (B j c)), mulVec_smul] at this
    have E := L.MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 complex_analytic_eq_lem_432.1.2 (u i + B i) (u j + B j)
    rw [matrix_linear_eq_of_cont_lem_18, matrix_linear_eq_of_cont_lem_18, L.matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, core_arithmetic_eq_of_abs_lem_32 w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50, L.matrix_linear_eq_lem_7480, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.matrixLinearDef_184 (IsSubmoduleAbsExistsPred58 i) (IsSubmoduleAbsExistsPred58 j), L.matrix_eq_lem_1910 (B i) (u j)] at E
    let K : IsPolynomialRingsEqPred490 n (MatrixLinearNs1250 m A) := matrix_eq_lem_36 i ∘ B j - matrix_eq_lem_36 j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : MatrixLinearNs1250 m A) : MatrixLinearNs1250 m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ matrix_eq_lem_36 i ∘ B j - φ ∘ matrix_eq_lem_36 j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j mvpolyPolyAbsDef_78, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm mvpolyPolyAbsDef_78),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 complex_analytic_eq_lem_432), one_mulVec] at F
    refine sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 linearRecurrenceDef_38 (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact matrix_linear_mem_lem_1880 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (h_le_hyp_14828 i))) (core_arithmetic_mem_lem_602 _ _ fun j _ => ideal_sum_eq_zero_lem h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (coeffDef_30 _ H μ _ * g).map (matrix_eq_lem_36 i) + coeffDef_30 _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, matrix_eq_lem_36 i (φ (X j)) • φ ∘ B j) * (coeffDef_30 _ H μ _ * g)
    simp only [polynomial_rings_eq_lem_3844, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [matrix_eq_zero_lem_228, show (coeffDef_30 _ H μ _).map (matrix_eq_lem_36 i) = 0 from core_arithmetic_eq_zero_lem_674 _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.matrix_linear_eq_lem_7480, complex_analytic_eq_lem_432.1.2, matrix_linear_eq_of_cont_lem_18, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, core_arithmetic_eq_of_abs_lem_56 w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (coeffDef_30 _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, G.linear_recurrence_eq_lem_504, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.sum_eq_zero_lem_176]⟩

end PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352
