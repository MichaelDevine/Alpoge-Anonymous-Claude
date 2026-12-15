import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs812MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.ArtinGaloisNs1916
open Matrix PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs812
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 combinatoricsGraphDef_32 toR)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 combinatorics_graph_eq_lem_20 core_arithmetic_eq_lem_17920 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 IsTensorLiouvilleExistsPred10 IsMatrixLinearIffPred110 IsMatrixLinearIffPred122 IsDetIffPred6 low MatrixLinearNs1276 IsConvexMeasureLtPred artin_galois_mem_lem_1100 absDef_574 toC)
variable {g r : ℕ} {c c' t : ℚ} {a a' : AbelianHeightsNs14 g ℚ} {v v' u b : MatrixLinearNs2262 g r ℚ} {S S' : MatrixLinearNs1734 r ℚ}

theorem matrix_linear_eq_lem_3186 (j : Fin r) (h : ∀ u : MatrixLinearNs2262 g r ℚ, a * u = a' * u) : a = a' := by
  ext i k
  simpa using congrFun₂ (h (single k j 1)) i j
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (h : ∀ q : MatrixLinearNs2262 g r ℚ, (vᵀ * J (Fin g) ℚ * q).trace = (v'ᵀ * J (Fin g) ℚ * q).trace) : v = v' := by
  have := congrArg (· * J (Fin g) ℚ) (ext_iff_trace_mul_right.2 h)
  simpa only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, neg_inj, transpose_inj] using this
theorem ArtinGaloisStruct2 (h : S.IsSymm) (p q : MatrixLinearNs2262 g r ℚ) : (S * matrixLinearDef_962 p q).trace = -2 * ((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
  have e : (S * (qᵀ * J (Fin g) ℚ * p)).trace = -((p * S)ᵀ * J (Fin g) ℚ * q).trace := by
    rw [trace_mul_comm, ← trace_transpose, Matrix.mul_assoc, transpose_mul, transpose_mul qᵀ, J_transpose, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
  rw [matrixLinearDef_962, Matrix.mul_sub, trace_sub, e, transpose_mul, h.eq]
  simp only [Matrix.mul_assoc]
  ring
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (j : Fin r) (α : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ) (h : ∀ m : MatrixLinearNs1734 r ℚ, m.IsSymm → ∀ p, α (p * m) = α p * m) (p : MatrixLinearNs2262 g r ℚ) :
    α p = (of fun i k => α (single k j 1) i j : AbelianHeightsNs14 g ℚ) * p := by
  have s : ∀ (k : Fin r) (p : MatrixLinearNs2262 g r ℚ), α (p * (single j k 1 : MatrixLinearNs1734 r ℚ)) = α p * (single j k 1 : MatrixLinearNs1734 r ℚ) := fun k p => by
    by_cases e : j = k
    · exact h _ (by simp [IsSymm, e]) p
    · have : (single j k 1 : MatrixLinearNs1734 r ℚ) = single j j 1 * (single j k 1 + single k j 1) := by simp [mul_add, e]
      rw [this, ← Matrix.mul_assoc, h _ (by simp [IsSymm, add_comm]), h _ (by simp [IsSymm]),   Matrix.mul_assoc]
  induction p using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q a b => rw [map_add, a, b, Matrix.mul_add]
  | h_std_basis i k x =>
    have : (single i k x : MatrixLinearNs2262 g r ℚ) = x • ((single i j 1 : MatrixLinearNs2262 g r ℚ) * (single j k 1 : MatrixLinearNs1734 r ℚ)) := by simp
    conv_lhs => rw [this, map_smul, s]
    ext a b
    by_cases e : b = k <;> simp [e, mul_comm]
def coreArithmeticDef_584 : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => matrix_linear_eq_lem_9940 g r (.inl i)) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def pS : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] MatrixLinearNs1734 r ℚ :=
  ⟨⟨fun A => A.submatrix (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inl i))) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem core_arithmetic_eq_lem_20302 : coreArithmeticDef_584 (linearRecurrenceDef c a v S) = v := by ext; change linearRecurrenceDef c a v S _ _ = _; simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]
theorem core_arithmetic_eq_zero_lem_730 : pS (linearRecurrenceDef c a v S) = S := by ext; change linearRecurrenceDef c a v S _ _ = _; simp [linearRecurrenceDef, core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_zero_lem_1312 : matrixLinearDef_962 v 0 = 0 := by simp [matrixLinearDef_962]
theorem coreArithmeticDef_32 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℚ) := by simp [PolynomialRingsNs660]
structure MatrixLinearNs2814 (φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) : Prop where
  par : ∀ A, IsTensorLiouvilleExistsPred10 A → IsTensorLiouvilleExistsPred10 (φ A)
  matrix_linear_le_of_matrix_lem_2 : ∀ A B, IsTensorLiouvilleExistsPred10 A → IsTensorLiouvilleExistsPred10 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A
  artin_galois_eq_of_matrix_lem : ∀ B, IsTensorLiouvilleExistsPred10 B → ∃ A, IsTensorLiouvilleExistsPred10 A ∧ φ A = B
  fix : ∀ S : MatrixLinearNs1734 r ℚ, S.IsSymm → φ (linearRecurrenceDef 0 0 0 S) = linearRecurrenceDef 0 0 0 S
section
variable (M : IsMatrixLinearIffPred110)
include M
theorem inj : linearRecurrenceDef c a v S = linearRecurrenceDef c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1
theorem IsMatrixSumEqPred2 (v v' : MatrixLinearNs2262 g r ℚ) : (matrixLinearDef_962 v v').IsSymm := ((M g r).1 ℚ 0 0 0 0 0 v v' 0 0).2.2.2.1
theorem matrix_linear_le_of_matrix_lem_2 (p : PolynomialRingsNs660 a) (p' : PolynomialRingsNs660 a') : linearRecurrenceDef c a v S * linearRecurrenceDef c' a' v' S' - linearRecurrenceDef c' a' v' S' * linearRecurrenceDef c a v S =
    linearRecurrenceDef 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (matrixLinearDef_962 v v' + (2 * c') • S - (2 * c) • S') :=
  ((M g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p'
theorem mvpoly_poly_eq_lem_1986 (p : PolynomialRingsNs660 a) : linearRecurrenceDef t a v S * linearRecurrenceDef 0 0 u S' - linearRecurrenceDef 0 0 u S' * linearRecurrenceDef t a v S = linearRecurrenceDef 0 0 (a * u - t • u) (matrixLinearDef_962 v u - (2 * t) • S') := by
  rw [matrix_linear_le_of_matrix_lem_2 M p coreArithmeticDef_32]; simp
theorem polynomial_rings_eq_lem_4406 (p : PolynomialRingsNs660 a) : linearRecurrenceDef t a v S * linearRecurrenceDef 1 0 b S' - linearRecurrenceDef 1 0 b S' * linearRecurrenceDef t a v S =
    linearRecurrenceDef 0 0 (a * b + v - t • b) (matrixLinearDef_962 v b + (2 : ℚ) • S - (2 * t) • S') := by
  rw [matrix_linear_le_of_matrix_lem_2 M p coreArithmeticDef_32]; simp
theorem add : linearRecurrenceDef c a v S + linearRecurrenceDef c' a' v' S' = linearRecurrenceDef (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 ℚ c c' 1 a a' v v' S S').1
theorem smul : t • linearRecurrenceDef c a v S = linearRecurrenceDef (t * c) (t • a) (t • v) (t • S) := by
  have z : linearRecurrenceDef (0 : ℚ) (0 : AbelianHeightsNs14 g ℚ) (0 : MatrixLinearNs2262 g r ℚ) 0 = 0 := by simpa using ((M g r).1 ℚ 0 0 1 0 0 0 0 0 0).1
  simpa [z] using ((M g r).1 ℚ 0 c t 0 a 0 v 0 S).1
theorem matrix_linear_eq_of_matrix_lem_4 {A : AbelianHeightsNs14 (g + r) ℚ} : IsTensorLiouvilleExistsPred10 A ↔ ∃ c a v S, PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = linearRecurrenceDef c a v S :=
  ⟨fun ⟨p, c, q⟩ => ⟨-c, ((M g r).2.1 ℚ A (-c)).1 ⟨p, by simpa using q⟩⟩,
    fun ⟨c, q⟩ => let ⟨p, q⟩ := ((M g r).2.1 ℚ A c).2 q; ⟨p, _, q⟩⟩
theorem P (c : ℚ) (v : MatrixLinearNs2262 g r ℚ) (p : PolynomialRingsNs660 a) (q : S.IsSymm) : IsTensorLiouvilleExistsPred10 (linearRecurrenceDef c a v S) := (matrix_linear_eq_of_matrix_lem_4 M).2 ⟨c, a, v, S, p, q, rfl⟩
def IsCoreArithmeticExistsPred374 : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ :=
  ⟨⟨fun v => linearRecurrenceDef 0 0 v 0, fun v w => by rw [add M]; simp⟩, fun t v => by rw [smul M]; simp⟩
variable (j : Fin r) {φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} (h : MatrixLinearNs2814 φ)
include j h
theorem E (c : ℚ) (v : MatrixLinearNs2262 g r ℚ) (p : PolynomialRingsNs660 a) (q : S.IsSymm) : ∃ a' v' S', PolynomialRingsNs660 a' ∧ S'.IsSymm ∧ φ (linearRecurrenceDef c a v S) = linearRecurrenceDef c a' v' S' := by
  obtain ⟨c', a', v', S', p', q', e⟩ := (matrix_linear_eq_of_matrix_lem_4 M).1 (h.par _ (P M c v p q))
  have := h.matrix_linear_le_of_matrix_lem_2 _ _ (P M c v p q) (P M 0 0 coreArithmeticDef_32 isSymm_one)
  rw [e, h.fix _ isSymm_one, mvpoly_poly_eq_lem_1986 M p, mvpoly_poly_eq_lem_1986 M p'] at this
  simp only [Matrix.mul_zero, smul_zero, sub_zero, matrix_linear_eq_zero_lem_1312, zero_sub] at this
  rw [h.fix _ (isSymm_one.smul _).neg, inj M] at this
  obtain rfl : c = c' := by simpa using congrFun₂ this.2.2.2 j j
  exact ⟨a', v', S', p', q', e⟩
theorem MatrixLinearNs996 (v : MatrixLinearNs2262 g r ℚ) : ∃ v' S', φ (linearRecurrenceDef 0 0 v 0) = linearRecurrenceDef 0 0 v' S' := by
  obtain ⟨a, v', S', p, q, e⟩ := E M j h 0 v coreArithmeticDef_32 isSymm_zero
  have D : ∀ b (u : MatrixLinearNs2262 g r ℚ), PolynomialRingsNs660 b → (b * a - a * b) * a - a * (b * a - a * b) = 0 ∧
      (b * a - a * b) * v' - a * (b * v' - a * u) = 0 := fun b u pb => by
    obtain ⟨y, polynomial_rings_eq_of_mvpoly_poly_lem_1356, mvpolyPolyMvpolyDef_202⟩ := h.artin_galois_eq_of_matrix_lem _ (P M 0 u pb isSymm_zero)
    obtain ⟨t, a₀, v₀, S₀, p₀, q₀, rfl⟩ := (matrix_linear_eq_of_matrix_lem_4 M).1 polynomial_rings_eq_of_mvpoly_poly_lem_1356
    have linear_recurrence_eq_lem_486 := h.matrix_linear_le_of_matrix_lem_2 _ _ polynomial_rings_eq_of_mvpoly_poly_lem_1356 (P M 0 v coreArithmeticDef_32 isSymm_zero)
    rw [mvpoly_poly_eq_lem_1986 M p₀, smul_zero, sub_zero] at linear_recurrence_eq_lem_486
    have linear_recurrence_eq_lem_500 := h.matrix_linear_le_of_matrix_lem_2 _ _ (P M 0 (a₀ * v - t • v) coreArithmeticDef_32 (IsMatrixSumEqPred2 M v₀ v)) (P M 0 v coreArithmeticDef_32 isSymm_zero)
    rw [mvpoly_poly_eq_lem_1986 M coreArithmeticDef_32, linear_recurrence_eq_lem_486, mvpolyPolyMvpolyDef_202, e, matrix_linear_le_of_matrix_lem_2 M pb p, matrix_linear_le_of_matrix_lem_2 M (matrix_linear_eq_lem_2094 pb p) p] at linear_recurrence_eq_lem_500
    simp only [Matrix.zero_mul, zero_smul, sub_zero, add_zero, mul_zero, smul_zero] at linear_recurrence_eq_lem_500
    rw [h.fix _ (IsMatrixSumEqPred2 M _ _), inj M] at linear_recurrence_eq_lem_500
    exact ⟨linear_recurrence_eq_lem_500.2.1.symm, linear_recurrence_eq_lem_500.2.2.1.symm⟩
  have a2 : a * a = 0 := matrix_linear_eq_lem_3186 j fun u => by
    rw [Matrix.mul_assoc, Matrix.zero_mul]
    simpa using (D 0 u coreArithmeticDef_32).2
  obtain rfl : a = 0 := norm_exists_lem_136 fun u => by
    have k : a * (a * MatrixLinearNs812.cont_measurable_norm_eq_lem u u - MatrixLinearNs812.cont_measurable_norm_eq_lem u u * a) - (a * MatrixLinearNs812.cont_measurable_norm_eq_lem u u - MatrixLinearNs812.cont_measurable_norm_eq_lem u u * a) * a = 0 := by
      rw [← (D _ 0 (matrix_linear_eq_lem_13444 u u)).1]; noncomm_ring
    have z : MatrixLinearNs812.cont_measurable_norm_eq_lem 0 u = 0 := by simp [MatrixLinearNs812.cont_measurable_norm_eq_lem]
    rw [matrix_linear_eq_lem_11418 p, mul_add, add_mul, add_sub_add_comm, matrix_linear_eq_lem_11418 p, matrix_linear_eq_lem_11418 p, mulVec_mulVec, a2, zero_mulVec, det_ne_zero_of_matrix_lem_30 u, z] at k
    rw [zero_mulVec]
    exact by_contra fun n => n (matrix_linear_eq_zero_lem_1366 n (by linear_combination (norm := module) (2 : ℚ)⁻¹ • k))
  exact ⟨v', S', e⟩
theorem WittSubspaceWeightNs10 : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ σ : MatrixLinearNs2262 g r ℚ → MatrixLinearNs1734 r ℚ, ∀ v S, S.IsSymm →
    φ (linearRecurrenceDef 0 0 v S) = linearRecurrenceDef 0 0 (γ * v) (σ v + S) := by
  obtain ⟨α, hα⟩ : ∃ α : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] MatrixLinearNs2262 g r ℚ, ∀ v, ∃ S', φ (linearRecurrenceDef 0 0 v 0) = linearRecurrenceDef 0 0 (α v) S' :=
    ⟨coreArithmeticDef_584 ∘ₗ φ ∘ₗ IsCoreArithmeticExistsPred374 M, fun v => by
      obtain ⟨v', S', e⟩ := MatrixLinearNs996 M j h v
      exact ⟨S', by rw [show (coreArithmeticDef_584 ∘ₗ φ ∘ₗ IsCoreArithmeticExistsPred374 M) v = v' from (congrArg coreArithmeticDef_584 e).trans core_arithmetic_eq_lem_20302]; exact e⟩⟩
  choose σ hα using hα
  have towerBound : ∀ m : MatrixLinearNs1734 r ℚ, m.IsSymm → ∀ p q, ((α p * m)ᵀ * J (Fin g) ℚ * α q).trace = ((p * m)ᵀ * J (Fin g) ℚ * q).trace :=
    fun m hm p q => by
      have k := h.matrix_linear_le_of_matrix_lem_2 _ _ (P M 0 p coreArithmeticDef_32 isSymm_zero) (P M 0 q coreArithmeticDef_32 isSymm_zero)
      rw [hα, hα, mvpoly_poly_eq_lem_1986 M coreArithmeticDef_32, mvpoly_poly_eq_lem_1986 M coreArithmeticDef_32] at k
      simp only [Matrix.zero_mul, zero_smul, sub_zero, mul_zero] at k
      rw [h.fix _ (IsMatrixSumEqPred2 M _ _), inj M] at k
      have := ArtinGaloisStruct2 hm (α p) (α q)
      rw [← k.2.2.2, ArtinGaloisStruct2 hm] at this
      linarith
  have IsMvpolyPolyIdealExistsPred44 := towerBound 1 isSymm_one
  simp only [Matrix.mul_one] at IsMvpolyPolyIdealExistsPred44
  have mvpoly_poly_ideal_mem_lem_34 : Function.Surjective α := LinearMap.surjective_of_injective fun p p' e => polynomial_rings_dvd_of_mvpoly_poly_lem fun q => by rw [← IsMvpolyPolyIdealExistsPred44, e, IsMvpolyPolyIdealExistsPred44]
  obtain ⟨γ, e⟩ : ∃ γ : AbelianHeightsNs14 g ℚ, ∀ p, α p = γ * p :=
    ⟨_, matrix_linear_prop_of_mvpoly_poly_lem_16 j α fun m hm p => polynomial_rings_dvd_of_mvpoly_poly_lem fun q => by obtain ⟨q, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 q; rw [IsMvpolyPolyIdealExistsPred44, towerBound m hm]⟩
  refine ⟨γ, SymplecticGroup.mem_iff'.2 (transpose_injective (matrix_linear_eq_lem_3186 j fun p => transpose_injective ?_)), σ, fun v S q => ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul _ p, transpose_transpose]
    exact ext_iff_trace_mul_right.2 fun q => by simpa only [e, transpose_mul, Matrix.mul_assoc] using IsMvpolyPolyIdealExistsPred44 p q
  · rw [show linearRecurrenceDef 0 0 v S = linearRecurrenceDef 0 0 v 0 + linearRecurrenceDef 0 0 0 S by rw [add M]; simp, map_add, hα, h.fix S q, add M]
    simp [e]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (M2 : IsMatrixLinearIffPred122) : ∃ γ ∈ symplecticGroup (Fin g) ℚ, ∃ b S₀, S₀.IsSymm ∧ φ (IsConvexMeasureLtPred g r) = linearRecurrenceDef 1 0 b S₀ ∧
    (∀ v, coreArithmeticDef_584 (φ (linearRecurrenceDef 0 0 v 0)) = γ * v) ∧ ∀ A, IsTensorLiouvilleExistsPred10 A → φ A * combinatorics_graph_eq_lem_20 γ b ((2 : ℚ)⁻¹ • S₀) = combinatorics_graph_eq_lem_20 γ b ((2 : ℚ)⁻¹ • S₀) * A := by
  obtain ⟨γ, s, σ, N⟩ := WittSubspaceWeightNs10 M j h
  have A1 : ∀ {t a v S a' v' S'}, PolynomialRingsNs660 a → S.IsSymm → PolynomialRingsNs660 a' → φ (linearRecurrenceDef t a v S) = linearRecurrenceDef t a' v' S' → a' = γ * a * γ⁻¹ :=
    fun {t a v S a' v' S'} p q p' e => by
      have : a' * γ = γ * a := matrix_linear_eq_lem_3186 j fun u => by
        have := h.matrix_linear_le_of_matrix_lem_2 _ _ (P M t v p q) (P M 0 u coreArithmeticDef_32 isSymm_zero)
        rw [e, N _ _ isSymm_zero, mvpoly_poly_eq_lem_1986 M p, mvpoly_poly_eq_lem_1986 M p', smul_zero, sub_zero, N _ _ (IsMatrixSumEqPred2 M _ _), inj M] at this
        have := this.2.2.1
        rw [Matrix.mul_sub, Matrix.mul_smul, sub_left_inj] at this
        rw [Matrix.mul_assoc, Matrix.mul_assoc, this]
      rw [← this, mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  obtain ⟨a₀, b, S₀, p₀, q₀, e₀⟩ := E M j h 1 0 coreArithmeticDef_32 isSymm_zero
  obtain rfl : a₀ = 0 := by simpa using A1 coreArithmeticDef_32 isSymm_zero p₀ e₀
  have A2 : ∀ {t a v S a' v' S'}, PolynomialRingsNs660 a → S.IsSymm → PolynomialRingsNs660 a' → φ (linearRecurrenceDef t a v S) = linearRecurrenceDef t a' v' S' →
      γ * v = a' * b + v' - t • b ∧ σ v + (2 : ℚ) • S = matrixLinearDef_962 v' b + (2 : ℚ) • S' - (2 * t) • S₀ :=
    fun {t a v S a' v' S'} p q p' e => by
      have := h.matrix_linear_le_of_matrix_lem_2 _ _ (P M t v p q) (P M 1 0 coreArithmeticDef_32 isSymm_zero)
      rw [e, e₀, polynomial_rings_eq_lem_4406 M p, polynomial_rings_eq_lem_4406 M p'] at this
      simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, matrix_linear_eq_zero_lem_1312] at this
      rw [N _ _ (q.smul _), inj M] at this
      exact this.2.2
  refine ⟨γ, s, b, S₀, q₀, e₀, fun v => by rw [N _ _ isSymm_zero, core_arithmetic_eq_lem_20302], fun A polynomial_rings_eq_lem_1446 => ?_⟩
  obtain ⟨t, a, v, S, p, q, rfl⟩ := (matrix_linear_eq_of_matrix_lem_4 M).1 polynomial_rings_eq_lem_1446
  obtain ⟨a', v', S', p', -, e⟩ := E M j h t v p q
  have linear_recurrence_eq_lem_476 := (A2 coreArithmeticDef_32 isSymm_zero coreArithmeticDef_32 (N v 0 isSymm_zero)).2
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := A2 p q p' e
  rw [e, (((M2 g r).1 ℚ).2.2 γ s b _).2.2 t a v S p, ← A1 p q p' e]
  generalize γ * v = x at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
  generalize a' * b = z at linear_recurrence_eq_lem_486 ⊢
  obtain rfl : v' = x - z + t • b := by rw [linear_recurrence_eq_lem_486]; abel
  congr 2
  simp only [matrixLinearDef_962, transpose_add, transpose_sub, transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul] at linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_500 ⊢
  linear_combination (norm := module) (-(2 : ℚ)⁻¹) • linear_recurrence_eq_lem_500 + (-(2 : ℚ)⁻¹) • linear_recurrence_eq_lem_476
end
end MixedShimura.MatrixLinearNs6.ArtinGaloisNs1916
