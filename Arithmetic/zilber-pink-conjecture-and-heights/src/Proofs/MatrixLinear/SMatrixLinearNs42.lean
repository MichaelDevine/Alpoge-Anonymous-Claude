import Proofs.MatrixLinear.SCoeffNatDeg

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix PureShimura PureShimura.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : SchemesCurvesNs262 n} {L' : MatrixMatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure MatrixLinearNs42 (D : SchemesCurvesNs262 n) (L' : MatrixMatrixSumStruct m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  matrix_linear_eq_lem_4104 : CoreArithmeticNs20 D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ CoreArithmeticNs20 D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem absDef_20 {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, CoreArithmeticNs20 D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * CoreArithmeticNs20 D R = M := matrix_eq_lem_776 fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [matrix_linear_eq_lem_8710, mulVec_sub, (matrix_linear_eq_zero_lem_1528 (matrix_abs_lt_lem_2 v)).1, sub_self, sum_eq_zero_lem_176, zero_mul])
theorem matrix_linear_eventually_lem_2 (D : SchemesCurvesNs262 n) : ∃ (m : ℕ) (L' : MatrixMatrixSumStruct m), ∃ α β, MatrixLinearNs42 D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := mvpoly_poly_ne_zero_lem_320 (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (CoreArithmeticNs20 D ℚ) ∘ₗ matrixDef_478 D.L ℚ)) fun x y h => by
    change CoreArithmeticNs20 D ℚ * ad D.L ℚ _ = 0 at *
    rw [matrix_linear_eq_lem_4996, mul_sub, ← mul_assoc, ← mul_assoc, h, ← matrix_linear_eq_zero_lem_884, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, CoreArithmeticNs20 D ℚ * β, by rw [← Matrix.mul_assoc, absDef_20 fun x => (b x).2, a], by rw [← Matrix.mul_assoc, matrix_linear_eq_lem_8814], b, c⟩
namespace MatrixLinearNs42
variable (A : MatrixLinearNs42 D L' α β) {x y : IsPolynomialRingsEqPred490 n R}
include A
theorem matrix_linear_mem_lem_1938 (u : IsPolynomialRingsEqPred490 m R) : mvpolyPolyMvpolyDef_106 R α *ᵥ mvpolyPolyMvpolyDef_106 R β *ᵥ u = u := by rw [mulVec_mulVec, ← matrix_eq_lem_2100, A.inv, matrix_eq_lem_1778, one_mulVec]
theorem matrix_linear_iff_lem_572 (u : IsPolynomialRingsEqPred490 m R) : mvpolyPolyMvpolyDef_106 R β *ᵥ u ∈ G D R 0 := by rw [← A.matrix_linear_eq_lem_4104, matrix_eq_lem_2100, matrix_linear_eq_lem_5262, ← mulVec_mulVec]; exact matrix_abs_lt_lem_2 _
theorem matrix_iff_lem_44 : mvpolyPolyMvpolyDef_106 R α *ᵥ x = 0 ↔ CoreArithmeticNs20 D R * ad D.L R x = 0 :=
  ⟨fun h => matrix_eq_zero_lem_182 fun φ => by
    rw [← matrix_linear_eq_lem_5262, matrix_eq_lem_744, submodule_mem_lem_92, (A.ker _).1 (by rw [← matrix_linear_eq_zero_lem_1356, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => matrix_eq_zero_lem_294 fun φ => by rw [matrix_linear_eq_zero_lem_1356, A.ker, ← submodule_mem_lem_92, ← matrix_eq_lem_744, matrix_linear_eq_lem_5262, h, Matrix.map_zero _ φ.map_zero]⟩
theorem mvpolyPolySuppDef_24 (x : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R α * ad D.L R x = ad L' R (mvpolyPolyMvpolyDef_106 R α *ᵥ x) * mvpolyPolyMvpolyDef_106 R α :=
  matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, submodule_mem_lem_92, submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, A.hom]
theorem matrix_linear_eq_lem_2952 (x y : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R α *ᵥ ad D.L R x *ᵥ y = ad L' R (mvpolyPolyMvpolyDef_106 R α *ᵥ x) *ᵥ mvpolyPolyMvpolyDef_106 R α *ᵥ y := by
  rw [mulVec_mulVec, A.mvpolyPolySuppDef_24, ← mulVec_mulVec]
theorem matrix_linear_eq_zero_lem_960 : mvpolyPolyMvpolyDef_106 R α * CoreArithmeticNs20 D R = mvpolyPolyMvpolyDef_106 R α := absDef_20 fun _ => A.matrix_iff_lem_44.2
theorem matrix_linear_iff_lem_906 : mvpolyPolyMvpolyDef_106 R α *ᵥ matrix_det_eq_lem_2 R D.w = 0 := A.matrix_iff_lem_44.2 (matrix_eq_lem_776 fun v => by
  rw [matrix_linear_eq_lem_8710, (matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158).1, ← mulVec_mulVec, ← W, submodule_iff_lem_66.1 (matrix_abs_lt_lem_2 v)]; simp)
theorem matrix_linear_iff_lem_946 (hx : x ∈ G D R 0) : mvpolyPolyMvpolyDef_106 R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.matrix_iff_lem_44, matrix_linear_eq_lem_8710, (matrix_linear_eq_zero_lem_1528 hx).1]
  exact ⟨fun h y m => by rw [← (matrix_linear_eq_zero_lem_1528 m).1, mulVec_mulVec, h, zero_mulVec], fun h => matrix_eq_lem_776 fun v => by
    rw [← mulVec_mulVec, h _ (matrix_abs_lt_lem_2 v), zero_mulVec]⟩
theorem matrix_linear_eq_lem_13656 (x y : IsPolynomialRingsEqPred490 n R) :
    (mvpolyPolyMvpolyDef_106 R α *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 L' R *ᵥ mvpolyPolyMvpolyDef_106 R α *ᵥ y = (CoreArithmeticNs20 D R * ad D.L R x * (CoreArithmeticNs20 D R * ad D.L R y)).trace := by
  have q : CoreArithmeticNs20 D R * ad D.L R y * mvpolyPolyMvpolyDef_106 R β * mvpolyPolyMvpolyDef_106 R α = CoreArithmeticNs20 D R * ad D.L R y := matrix_eq_lem_776 fun v => by
    have := congrArg (· *ᵥ y) (A.matrix_iff_lem_44.1 (show mvpolyPolyMvpolyDef_106 R α *ᵥ (v - mvpolyPolyMvpolyDef_106 R β *ᵥ mvpolyPolyMvpolyDef_106 R α *ᵥ v) = 0 by rw [mulVec_sub, A.matrix_linear_mem_lem_1938, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [matrix_eq_lem_1910, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [matrix_linear_eq_lem_12614, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (mvpolyPolyMvpolyDef_106 R α)]
  refine congrArg _ (matrix_eq_lem_776 fun u => ?_)
  simp only [← Matrix.mul_assoc, A.matrix_linear_eq_zero_lem_960]
  simp only [← mulVec_mulVec, A.matrix_linear_eq_lem_2952]
  rw [mulVec_mulVec _ (mvpolyPolyMvpolyDef_106 R α), A.matrix_linear_eq_zero_lem_960, A.matrix_linear_eq_lem_2952, A.matrix_linear_mem_lem_1938]
end MatrixLinearNs42

theorem mvpoly_poly_nat_deg_le_lem_46 {L : MatrixMatrixSumStruct n} {δ : CoreArithmeticNs1920 n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : IsPolynomialRingsEqPred490 n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314,
    hx, hu, mulVec_neg, matrix_linear_eq_lem_11984, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem matrix_exists_lem_38 {L : MatrixMatrixSumStruct n} (y : IsPolynomialRingsEqPred490 n R) : (matrix_linear_mem_lem_2370 L R * matrixDef_210 L y)ᵀ = matrix_linear_mem_lem_2370 L R * matrixDef_210 L y := by
  have := matrix_linear_eq_lem_290 (L := L) y
  simp only [matrixDef_210, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, matrix_eq_zero_lem_248]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : IsPolynomialRingsEqPred490 n ℝ}
theorem matrix_linear_lt_lem_240 (h : ConvexMeasureNs26 D J) {x : IsPolynomialRingsEqPred490 n ℝ} (hx : x ∈ G D ℝ 0) (z : CoreArithmeticNs20 D ℝ * ad D.L ℝ x ≠ 0) :
    (CoreArithmeticNs20 D ℝ * ad D.L ℝ x * (CoreArithmeticNs20 D ℝ * ad D.L ℝ (matrixDef_210 D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : CoreArithmeticNs1920 n ℝ, ∀ v, H *ᵥ v = CoreArithmeticNs20 D ℝ *ᵥ v - absDef_436 D ℝ (CoreArithmeticNs20 D ℝ *ᵥ v) • matrix_det_eq_lem_2 ℝ D.w :=
    ⟨(1 - vecMulVec (matrix_det_eq_lem_2 ℝ D.w) _) * CoreArithmeticNs20 D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, absDef_436, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (matrix_abs_lt_lem_2 v) ((G D ℝ 0).smul_mem _ polynomial_rings_lt_lem_158)
  have h1 : ∀ y ∈ G D ℝ 0, CoreArithmeticNs20 D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨matrix_eq_lem_776 fun v => by rw [matrix_linear_eq_lem_8710, (matrix_linear_eq_zero_lem_1528 m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, matrix_linear_mem_lem_626 m]; simp,
      matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (matrix_linear_eq_zero_lem_1528 (matrix_linear_eq_zero_lem_640 m (h0 v))).1, matrix_linear_eq_zero_lem_242, zero_smul, sub_zero]⟩
  have mt : matrixDef_210 D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (matrix_linear_eq_zero_lem_640 (j := 0) h.1 (matrix_linear_eq_zero_lem_640 (j := 0) h.1 hx)))
  have h2 : matrixDef_210 D.L J * (ad D.L ℝ (matrixDef_210 D.L J *ᵥ x) * H) = ad D.L ℝ x * matrixDef_210 D.L J * H := matrix_eq_lem_776 fun v => by
    simp only [← mulVec_mulVec]
    exact mvpoly_poly_nat_deg_le_lem_46 (matrix_linear_eq_lem_128 J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (matrix_linear_eq_zero_lem_640 hx (matrix_linear_eq_zero_lem_640 (j := 0) h.1 (h0 v)))).1
  refine LT.A.poly_exists_lem_24 (Q := -(Hᵀ * (matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, matrix_exists_lem_38, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ core_arithmetic_eq_of_tendsto_lem (normSumDef_16 h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := matrix_linear_eq_lem_290 (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L J * H + 1 - H)) - Hᵀ * c * matrixDef_210 D.L J * H -
      Hᵀ * matrix_linear_mem_lem_2370 D.L ℝ * h2 - (Hᵀ * matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L J + 1 - Hᵀ) * b
theorem MatrixLinearNs42.matrix_linear_nonempty_lem_12 (A : MatrixLinearNs42 D L' α β) (h : ConvexMeasureNs26 D J) : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J ∈ PureShimura.matrix_linear_nonempty_lem_12 L' := by
  refine ⟨matrix_eq_lem_776 fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (matrix_exists_lem_38 _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.matrix_linear_eq_lem_2952, A.matrix_linear_mem_lem_1938] using congrArg (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ ·) (h.2.1 _ (A.matrix_linear_iff_lem_572 u)).1
  · have := matrix_linear_lt_lem_240 h (A.matrix_linear_iff_lem_572 u) fun z => u0 ((A.matrix_linear_mem_lem_1938 u).symm.trans (A.matrix_iff_lem_44.2 z))
    rw [← A.matrix_linear_eq_lem_13656] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, matrixDef_210, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (mvpolyPolyMvpolyDef_106 ℝ α), mulVec_smul (mvpolyPolyMvpolyDef_106 ℝ α), A.matrix_linear_eq_lem_2952, A.matrix_linear_mem_lem_1938] using this

def MatrixLinearNs2040 (D : SchemesCurvesNs262 n) (J χ : IsPolynomialRingsEqPred490 n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem polynomial_rings_eq_lem_5700 {a a' : CoreArithmeticNs1920 n ℝ} (ha : MatrixLinearNs2814 D.L a) (e : a * a' = 1) (w : a *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : ConvexMeasureNs26 D J) : ConvexMeasureNs26 D (a *ᵥ J) ∧ ∀ χ, MatrixLinearNs2040 D J χ → MatrixLinearNs2040 D (a *ᵥ J) χ := by
  have g : ∀ {b : CoreArithmeticNs1920 n ℝ}, MatrixLinearNs2814 D.L b → b *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [submodule_iff_lem_66, ← mulVec_smul, ← submodule_iff_lem_66.1 m, W, hb.matrix_linear_le_of_matrix_lem_2, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.core_arithmetic_eq_lem_90 e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.matrix_linear_mem_lem_2370 e]
  have p : ∀ χ, MatrixLinearNs2040 D J χ → MatrixLinearNs2040 D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, sumDef_200, rfl⟩ := s _ v m
    rw [← ha.matrix_linear_le_of_matrix_lem_2, ← ha.matrix_linear_le_of_matrix_lem_2, f _ (matrix_linear_eq_zero_lem_640 my (matrix_linear_eq_zero_lem_640 (j := 0) h.1 my))]
    exact p y my (sumDef_200 v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, sumDef_200, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.matrix_linear_le_of_matrix_lem_2] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (sumDef_200 x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.matrix_linear_le_of_matrix_lem_2] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.matrix_linear_le_of_matrix_lem_2] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.matrix_linear_le_of_matrix_lem_2, h3 s m, mulVec_zero]
theorem matrix_linear_eq_lem_9058 {N : CoreArithmeticNs1920 n ℝ} {v : IsPolynomialRingsEqPred490 n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.artin_galois_eq_of_matrix_lem_90 (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev LinearRecurrenceNatNs8 (D : SchemesCurvesNs262 n) (J₀ : IsPolynomialRingsEqPred490 n ℝ) := connectedComponentIn {J | ConvexMeasureNs26 D J} J₀
def PolynomialRingsNs1332 (D : SchemesCurvesNs262 n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : IsPolynomialRingsEqPred490 n ℝ) : Prop := (∀ χ, MatrixLinearNs2040 D J₀ χ → MatrixLinearNs2040 D J χ) ∧
  ∀ z ∈ G D ℝ 0, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0 → z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (J - J₀) = 0
theorem LinearRecurrenceNatNs8.convex_measure_le_lem_18 (h : J ∈ LinearRecurrenceNatNs8 D J₀) : ConvexMeasureNs26 D J := connectedComponentIn_subset {J | ConvexMeasureNs26 D J} J₀ h
namespace MatrixLinearNs42
variable (A : MatrixLinearNs42 D L' α β)
include A
theorem combinatorics_graph_exists_lem_4 (h : ConvexMeasureNs26 D J₀) : MapsTo (mvpolyPolyMvpolyDef_106 ℝ α).mulVec (LinearRecurrenceNatNs8 D J₀) (PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (mvpolyPolyMvpolyDef_106 ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := PureShimura.matrix_linear_nonempty_lem_12 L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.matrix_linear_nonempty_lem_12 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 q)) (mem_image_of_mem _ m)
theorem combinatorics_graph_eq_lem_462 (h : ConvexMeasureNs26 D J₀) {y : IsPolynomialRingsEqPred490 m ℝ} (hy : y ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J₀)) : ∃ J ∈ LinearRecurrenceNatNs8 D J₀, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J = y ∧ PolynomialRingsNs1332 D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (matrix_linear_eq_lem_10916 m L' _ (A.matrix_linear_nonempty_lem_12 h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, IsPolynomialRingsExistsPred146, MatrixLinearNs1718, rfl⟩ : ∃ Y ∈ G D ℝ 0, absDef_436 D ℝ Y = 0 ∧ mvpolyPolyMvpolyDef_106 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.matrix_linear_iff_lem_572 Z) ((G D ℝ 0).smul_mem _ polynomial_rings_lt_lem_158),
    by rw [inj_card_abs_le_lem, core_arithmetic_eq_of_tendsto_lem (normSumDef_16 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.matrix_linear_iff_lem_906, A.matrix_linear_mem_lem_1938, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => polynomial_rings_eq_lem_5700 (a := exp (t • ad D.L ℝ Y)) (matrix_linear_eq_zero_lem_1314 (L := D.L) t Y ▸ core_arithmetic_mem_lem_320 _) (core_arithmetic_eq_lem_19690 _)
    (matrix_linear_eq_lem_9058 (by rw [smul_mulVec, matrix_linear_mem_lem_626 IsPolynomialRingsExistsPred146]; simp)) (fun s m => matrix_linear_eq_lem_9058 (by rw [smul_mulVec, matrix_linear_eq_lem_6646 (normSumDef_16 h) _ m, MatrixLinearNs1718]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((core_arithmetic_eq_of_cont_lem_30 (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.artin_galois_eq_of_matrix_lem_90 (A.mvpolyPolySuppDef_24 Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← matrix_linear_eq_lem_9058 (N := ad D.L ℝ Y) (v := z) (by rw [matrix_eq_lem_1910, (A.matrix_linear_iff_lem_946 z0).1 q Y IsPolynomialRingsExistsPred146, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (core_arithmetic_mem_lem_320 Y).matrix_linear_mem_lem_2370 (core_arithmetic_eq_lem_19690 _)]
theorem submoduleDef_248 (h : ConvexMeasureNs26 D J) (d0 : d ∈ G D ℝ 0) (q : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ d = 0) (a : matrix_det_eq_lem_2 ℝ D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((matrix_linear_eq_lem_2948 _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, matrix_eq_lem_1910 J d, (A.matrix_linear_iff_lem_946 d0).1 q J h.1] at this
  simp [b] at this
theorem convexMeasureDef_696 (h : ConvexMeasureNs26 D J) (h' : ConvexMeasureNs26 D J') (q : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.matrix_linear_iff_lem_946 (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have matrix_linear_ne_zero_lem_38 : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [matrix_linear_eq_lem_7996, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine matrix_eq_lem_776 fun v => ?_
  rw [← matrix_linear_exists_lem_22 (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (matrix_abs_lt_lem_2 v), matrix_linear_ne_zero_lem_38 _ (log_sum_prod_exists_lem v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (BinaryPolynomial D ℝ *ᵥ v), z _ (matrix_abs_lt_lem_2 v), matrix_linear_ne_zero_lem_38 _ (log_sum_prod_exists_lem v), ← pow_succ]
  rw [matrix_linear_eq_lem_4996, sum_eq_zero_lem_176, matrix_linear_eq_lem_7996] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (prod_eq_lem_6 v)).1
  have a2 := (h.2.2.1.choose_spec _ (matrix_linear_eq_zero_lem_640 (j := 0) h'.1 (prod_eq_lem_6 v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (prod_eq_lem_6 v)).1
  have polynomial_rings_le_lem_1128 := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (prod_eq_lem_6 v)).1
  rw [matrix_linear_eq_lem_7996]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - polynomial_rings_le_lem_1128)
theorem abs_exists_lem_148 (h : ConvexMeasureNs26 D J₀) (matrix_eq_zero_lem_168 : J ∈ LinearRecurrenceNatNs8 D J₀) : PolynomialRingsNs1332 D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : CoreArithmeticNs1920 n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (CoreArithmeticNs20 D ℝ *ᵥ v - mvpolyPolyMvpolyDef_106 ℝ β *ᵥ mvpolyPolyMvpolyDef_106 ℝ α *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x :=
    ⟨(CoreArithmeticNs20 D ℝ - mvpolyPolyMvpolyDef_106 ℝ β * mvpolyPolyMvpolyDef_106 ℝ α)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((mvpolyPolyMvpolyDef_106 ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - CoreArithmeticNs20 D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - CoreArithmeticNs20 D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at matrix_linear_ne_zero_lem_334
      exact A.submoduleDef_248 h (matrix_linear_ne_zero_lem_334 ▸ matrix_abs_lt_lem_2 x) witt_subspace_eq_lem_336 (by simpa [core_arithmetic_exists_lem_182, A.matrix_linear_iff_lem_906, matrix_linear_eq_zero_lem_1528 polynomial_rings_lt_lem_158, -mulVec_mulVec] using (e (matrix_det_eq_lem_2 ℝ D.w) x).symm)
        (by simpa [core_arithmetic_exists_lem_182, witt_subspace_eq_lem_336, ← matrix_linear_ne_zero_lem_334, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ LinearRecurrenceNatNs8 D J₀, f J ≠ 0 → f J = 1 ∧ PolynomialRingsNs1332 D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.combinatorics_graph_eq_lem_462 h (A.combinatorics_graph_exists_lem_4 h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m).1 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m').1
    have q' : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (matrix_abs_lt_lem_2 _) (A.matrix_linear_iff_lem_572 _))
      (by rw [mulVec_sub, A.matrix_linear_mem_lem_1938, mulVec_mulVec, A.matrix_linear_eq_zero_lem_960, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - CoreArithmeticNs20 D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (matrix_linear_eq_zero_lem_1528 d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have matrix_linear_eq_lem_9940 : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.convexMeasureDef_696 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m) (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m') q')
    exact ⟨by simp [matrix_linear_eq_lem_9940], sub_eq_zero.1 (A.submoduleDef_248 h d0 q' (by simp [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_9940]) (by simp [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_9940])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((matrixDef_478 D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J matrix_eq_zero_lem_168 fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value matrix_eq_zero_lem_168 (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, sum_eq_zero_lem_176]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem convex_measure_eq_of_bij_lem (h : ConvexMeasureNs26 D J₀) : BijOn (mvpolyPolyMvpolyDef_106 ℝ α).mulVec (LinearRecurrenceNatNs8 D J₀) (PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L' (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J₀)) := by
  refine ⟨A.combinatorics_graph_exists_lem_4 h, fun J m J' m' q => ?_, fun y hy => (A.combinatorics_graph_eq_lem_462 h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m).1 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m').1
  have q' : mvpolyPolyMvpolyDef_106 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0 → z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.abs_exists_lem_148 h m).2 z a b, (A.abs_exists_lem_148 h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.submoduleDef_248 h d0 q' (k _ polynomial_rings_lt_lem_158 A.matrix_linear_iff_lem_906) (k _ d0 q'))
theorem inj_exists_of_matrix_lem : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end MatrixLinearNs42
theorem deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := matrix_linear_eventually_lem_2 D
  ⟨⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩, α, A.inj_exists_of_matrix_lem, A.hom, fun _ hx => A.matrix_linear_iff_lem_946 (R := ℚ) hx, rfl, A.convex_measure_eq_of_bij_lem h, fun _ matrix_eq_zero_lem_168 z z0 q =>
    (A.abs_exists_lem_148 h matrix_eq_zero_lem_168).2 _ (matrix_linear_mem_lem_1398 (Rat.castHom ℝ) z0) ((matrix_linear_eq_of_matrix_lem_546 α z).trans (funext fun i => by simp [q]))⟩
end MixedShimura.S
