import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.MatrixLinear.MatrixLinearNs718MatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs718MvpolyPolyEq

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def IsCoreArithmeticIffPred12 (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem matrix_iff_lem_48 {a : PolynomialRingsStruct384 (Fin g)} : a ∈ MatrixLinearNs2444 (Fin g) ↔ IsCoreArithmeticIffPred12 a.1 ∧ IsCoreArithmeticIffPred12 a.2 := by
  rw [complex_analytic_iff_lem_32]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v core_arithmetic_eq_lem_15176 using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext core_arithmetic_eq_lem_15176)⟩

theorem core_arithmetic_ne_lem_108 (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : IsCoreArithmeticIffPred12 x) :
    IsCoreArithmeticIffPred12 (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem core_arithmetic_eq_lem_25188 {x y : Fin g → ℚ} (h : IsCoreArithmeticIffPred12 x) (h' : IsCoreArithmeticIffPred12 y) : IsCoreArithmeticIffPred12 (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem core_arithmetic_eq_lem_11848 {x y : Fin g → ℚ} (h : IsCoreArithmeticIffPred12 x) (h' : IsCoreArithmeticIffPred12 y) : IsCoreArithmeticIffPred12 (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem inj_ne_zero_lem {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem core_arithmetic_iff_lem_12 {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ} (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← inj_ne_zero_lem, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem mvpoly_poly_iff_lem {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g → ℚ} :
    IsCoreArithmeticIffPred12 x ↔ IsCoreArithmeticIffPred12 (A.map Int.cast *ᵥ x) := by
  refine ⟨core_arithmetic_ne_lem_108 A, fun k => ?_⟩
  have := core_arithmetic_ne_lem_108 B k
  rwa [mulVec_mulVec, core_arithmetic_iff_lem_12 h, one_mulVec] at this

theorem core_arithmetic_eq_of_matrix_lem_798 (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    artinGaloisDef_132 (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ artinGaloisDef_132 fun i => x i := by
  funext i; simp [artinGaloisDef_132, mulVec, dotProduct]

theorem core_arithmetic_prop_of_matrix_lem_54 (s : MatrixLinearNs1282 Ω) {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) :
    MatrixLinearNs1282 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, core_arithmetic_iff_lem_12 h, one_mulVec] using this

theorem core_arithmetic_eq_of_matrix_lem_422 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    matrixLinearDef_20 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = matrixLinearDef_20 Ω z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold CoreArithmeticNs1168.K.matrixLinearDef_20
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem core_arithmetic_eq_of_matrix_lem_338 {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (a : PolynomialRingsStruct384 (Fin g)) : CoreArithmeticNs1748 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (linear_recurrence_eq_of_computable_lem a) =
      CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : convex_measure_exists_lem_240 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (linear_recurrence_eq_of_computable_lem a) = (U.map Int.cast)ᵀ *ᵥ
      convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [convex_measure_exists_lem_240, linear_recurrence_eq_of_computable_lem, core_arithmetic_eq_of_matrix_lem_798]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      core_arithmetic_iff_lem_12 h2, one_mulVec]
  unfold CoreArithmeticNs1748
  rw [k, core_arithmetic_eq_of_matrix_lem_422 h h', dotProduct_mulVec, vecMul_transpose]
  simp only [linear_recurrence_eq_of_computable_lem, core_arithmetic_eq_of_matrix_lem_798]

theorem core_arithmetic_exists_of_matrix_lem_26 (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    MatrixLinearNs1282 ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, CoreArithmeticNs2062 M ∧ matrixDef_726 r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M (matrixDef_726 r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨core_arithmetic_prop_of_matrix_lem_54 s h, ?_⟩
  obtain ⟨M, m, k⟩ := core_arithmetic_prop_lem_2070 d z (fun a : PolynomialRingsStruct384 (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [matrix_iff_lem_48, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul, ← mvpoly_poly_iff_lem h, ← mvpoly_poly_iff_lem h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, core_arithmetic_prop_of_matrix_lem_54 s h, one_ne_zero, fun a => by
      simp [core_arithmetic_eq_of_matrix_lem_338 h h', matrix_linear_ne_zero_lem_322]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by simp [core_arithmetic_eq_of_matrix_lem_338 h h', matrix_linear_ne_zero_lem_322]).trans (one_smul _ _)⟩

theorem core_arithmetic_eq_of_matrix_lem_158 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, if_neg q, if_neg (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact if_pos (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (if_neg (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem core_arithmetic_prop_of_matrix_lem_44 (s : MatrixLinearNs1282 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    MatrixLinearNs1282 (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem core_arithmetic_eq_of_matrix_lem_754 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    matrixLinearDef_20 (Ω + B.map Int.cast) z = matrixLinearDef_20 Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold CoreArithmeticNs1168.K.matrixLinearDef_20
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := core_arithmetic_eq_of_matrix_lem_158 b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (ex (_ + (_ + _))), ← sum_prod_mem_lem_78 k, ← matrix_linear_eq_lem_4958]
  congr 1
  ring

theorem core_arithmetic_eq_of_matrix_lem_836 {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (a : PolynomialRingsStruct384 (Fin g)) :
    CoreArithmeticNs1748 (Ω + B.map Int.cast) (linear_recurrence_eq_of_computable_lem a) = ex ((-(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2) : ℚ) : ℂ) *
      CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : convex_measure_exists_lem_240 Ω (linear_recurrence_eq_of_computable_lem (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) =
      convex_measure_exists_lem_240 (Ω + B.map Int.cast) (linear_recurrence_eq_of_computable_lem a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [convex_measure_exists_lem_240, linear_recurrence_eq_of_computable_lem, artinGaloisDef_132, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc]
  unfold CoreArithmeticNs1748
  rw [k, core_arithmetic_eq_of_matrix_lem_754 b, ← mul_assoc, ← matrix_linear_eq_lem_4958, dotProduct_add]
  congr 2
  simp [linear_recurrence_eq_of_computable_lem, artinGaloisDef_132, dotProduct]

theorem core_arithmetic_exists_of_matrix_lem_16 (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    MatrixLinearNs1282 (Ω + B.map Int.cast) ∧ ∃ M, CoreArithmeticNs2062 M ∧ matrixDef_726 r (Ω + B.map Int.cast) = M (matrixDef_726 r Ω) := by
  refine ⟨core_arithmetic_prop_of_matrix_lem_44 s b, ?_⟩
  obtain ⟨M, m, k⟩ := core_arithmetic_prop_lem_2070 d z (fun a : PolynomialRingsStruct384 (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [matrix_iff_lem_48, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := core_arithmetic_ne_lem_108 B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨core_arithmetic_eq_lem_25188 h', fun k => by simpa using core_arithmetic_eq_lem_11848 k h'⟩)
    (matrix_iff_lem_48.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (matrix_iff_lem_48.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, core_arithmetic_prop_of_matrix_lem_44 s b, one_ne_zero, fun a => by rw [core_arithmetic_eq_of_matrix_lem_836 b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [core_arithmetic_eq_of_matrix_lem_836 b, one_mul]).trans (one_smul _ _)⟩

theorem norm_exists_lem_180 (d : 2 ∣ r) (z : r ≠ 0) (s : MatrixLinearNs1282 Ω) (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), MatrixLinearNs1282 Ω' ∧ CoreArithmeticNs2062 M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ matrixDef_726 r Ω' = c • M (matrixDef_726 r Ω) := by
  have e : ∀ a : PolynomialRingsStruct384 (Fin g), linear_recurrence_eq_of_computable_lem (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i)) =
      (Function.update (linear_recurrence_eq_of_computable_lem a).1 i ((linear_recurrence_eq_of_computable_lem a).2 i), Function.update (linear_recurrence_eq_of_computable_lem a).2 i (-(linear_recurrence_eq_of_computable_lem a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [linear_recurrence_eq_of_computable_lem, q]
  obtain ⟨M, m, k⟩ := core_arithmetic_prop_lem_2070 d z (fun a : PolynomialRingsStruct384 (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [matrix_iff_lem_48, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (matrix_iff_lem_48.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := matrix_linear_eq_of_norm_lem_2 s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, matrix_linear_ne_zero_lem_322]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := matrix_linear_eq_of_norm_lem_2 s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, matrix_linear_ne_zero_lem_322]⟩

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
