import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.CoreArithmetic.PolynomialRingsNs526MatrixEq1324
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762
open L (MatrixLinearNs2814 det_ne_zero_lem_14)
namespace PolynomialRingsNs1846
variable {D : PolynomialRingsNs280} {d M n : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ}
theorem matrix_eq_lem_2266 {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 M A B ↔ ∃ X : CoreArithmeticNs1920 n ℤ, A = B + (M : ℤ) • X :=
  ⟨fun h => by
    choose X e using h
    exact ⟨of X, Matrix.ext fun i j => sub_eq_iff_eq_add'.1 (e i j)⟩, fun ⟨X, e⟩ i j => ⟨X i j, sub_eq_iff_eq_add'.2 (congrFun₂ e i j)⟩⟩
theorem matrix_eq_lem_944 (e : ℕ) (A : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 ((e : ℤ) • A) = (e : ℚ) • matrixMatrixDef_106 A :=
  Matrix.ext fun _ _ => (Int.cast_mul _ _).trans (congrArg (· * _) (Int.cast_natCast e))
theorem matrix_eq_lem_684 (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A + B) = matrixMatrixDef_106 A + matrixMatrixDef_106 B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem matrix_linear_eq_of_ideal_lem {e : ℕ} (p : 0 < e) {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {a b : V}
    (h : (e : K) • a = (e : K) • b) : a = b := smul_right_injective _ (Nat.cast_ne_zero.2 p.ne' : (e : K) ≠ 0) h
theorem artin_galois_le_lem_2804 (h : ArtinGaloisNs3002 D D d α) {A : CoreArithmeticNs1920 D.n ℤ} (e : matrixMatrixDef_106 A = α) (c : MatrixLinearNs774 M A 1) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ.1 = A := by
  have k := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 (L := D.L) h.2.1.1 (core_arithmetic_eq_lem_13728 h))
  rw [det_mul, det_mul, det_transpose, ← e, show (matrixMatrixDef_106 A).det = (A.det : ℚ) from (Int.cast_det A).symm] at k
  have u : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨A.det, by
    exact_mod_cast mul_right_cancel₀ (det_ne_zero_lem_14 (R := ℚ) D.mem)
      (show (A.det : ℚ) * A.det * (matrix_linear_mem_lem_2370 D.L ℚ).det = 1 * (matrix_linear_mem_lem_2370 D.L ℚ).det by linear_combination k)⟩
  obtain ⟨γ, a, rfl⟩ := artin_galois_eq_lem_3544 h e (B := A⁻¹) (inv_eq_right_inv (by rw [← e, ← matrix_eq_lem_1324, mul_nonsing_inv _ u, matrix_eq_lem_350])).symm
  exact ⟨γ, core_arithmetic_iff_lem_334.2 ⟨a, c⟩, rfl⟩
theorem coreArithmeticDef_68 (h' : ArtinGaloisNs3002 D D d β) {A B W : CoreArithmeticNs1920 D.n ℤ} (a : matrixMatrixDef_106 A = (d : ℚ) • α) (b : matrixMatrixDef_106 B = (d : ℚ) • β) (c : MatrixLinearNs774 (M * d ^ 2) A (W * B)) :
    ∃ G, matrixMatrixDef_106 G = α * β⁻¹ ∧ MatrixLinearNs774 M G W := by
  obtain ⟨B', b'⟩ := (complex_analytic_iff_lem_66.1 h').2.2.2.2.2
  obtain ⟨X, e⟩ := matrix_eq_lem_2266.1 c
  refine ⟨W + (M : ℤ) • (X * B'), matrix_linear_eq_of_ideal_lem (K := ℚ) h'.1 ?_, matrix_eq_lem_2266.2 ⟨_, rfl⟩⟩
  rw [← smul_mul_assoc (d : ℚ) α, ← a, e, matrix_eq_lem_684, matrix_eq_lem_684, matrix_eq_lem_944, matrix_eq_lem_944, matrix_eq_lem_1324, matrix_eq_lem_1324, b, b', add_mul, mul_assoc]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, core_arithmetic_eq_lem_13728 h', mul_one]
  congr 2
  push_cast
  ring
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (h : ArtinGaloisNs3002 D D d α) : D.MatrixLinearNs62 D α :=
  ⟨(rank_of_isUnit α (isUnit_iff_exists.2 ⟨_, core_arithmetic_eq_lem_13728 h, core_arithmetic_eq_lem_21856 h⟩)).trans (Fintype.card_fin _), rfl, h.2.1⟩
end PolynomialRingsNs1846
open PolynomialRingsNs1846
theorem abs_eq_lem_1206 : IsSchemesCurvesExistsPred14 := fun D => by
  refine ⟨fun M γ m => ⟨matrix_linear_mem_lem_924 m, (core_arithmetic_iff_lem_334.1 m).2, core_arithmetic_eq_lem_4192 γ, fun M' c => core_arithmetic_iff_lem_334.2 ⟨(core_arithmetic_iff_lem_334.1 m).1, c⟩⟩, fun d α h =>
    ⟨isUnit_iff_exists.2 ⟨_, core_arithmetic_eq_lem_13728 h, core_arithmetic_eq_lem_21856 h⟩, core_arithmetic_eq_lem_25606 h, fun _ _ => complex_analytic_prop_lem_10 h, fun _ _ => core_arithmetic_exists_lem_264 h⟩, fun d M l => ?_,
    fun d α h a b => ext_iff_mulVec.2 fun x => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  · obtain rfl | p := d.eq_zero_or_pos
    · exact ⟨∅, fun α h => h.1.false.elim⟩
    have : NeZero (M * d ^ 2) := ⟨(mul_pos l.1 (pow_pos p 2)).ne'⟩
    let z : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n ℤ := fun α => of fun i j => (d * α i j).num
    let f : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n (ZMod (M * d ^ 2)) := fun α => (z α).map Int.cast
    have k : ∀ α, ArtinGaloisNs3002 D D d α → matrixMatrixDef_106 (z α) = (d : ℚ) • α := fun α h => Matrix.ext fun i j =>
      Rat.coe_int_num_of_den_eq_one (h.2.2.choose_spec.2.2.2 i j).1
    refine ⟨(Set.finite_range (Function.invFunOn f {α | ArtinGaloisNs3002 D D d α})).toFinset, fun α h =>
      ⟨_, (Set.Finite.mem_toFinset _).2 ⟨f α, rfl⟩, ?_⟩⟩
    have h' : ArtinGaloisNs3002 D D d _ := Function.invFunOn_apply_mem (f := f) (s := {α | ArtinGaloisNs3002 D D d α}) h
    have e := Function.invFunOn_apply_eq (f := f) (s := {α | ArtinGaloisNs3002 D D d α}) h
    obtain ⟨G, g, c⟩ := coreArithmeticDef_68 (M := M) (W := 1) h' (k _ h) (k _ h') fun i j => by
      rw [one_mul]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ e i j)
    obtain ⟨γ, m, rfl⟩ := artin_galois_le_lem_2804 (complex_analytic_prop_lem_10 h (core_arithmetic_eq_lem_25606 h')) g c
    exact ⟨γ, m, by rw [g, mul_assoc, core_arithmetic_eq_lem_21856 h', mul_one]⟩
  · rw [← sub_mulVec] at z
    have e : ((α - 1) *ᵥ x) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ (α - 1) *ᵥ x = 0 := by
      have k := b _ (a x)
      generalize hc : (α - 1) *ᵥ x = c at k
      conv_lhs => enter [1]; rw [← hc]
      rw [sub_mulVec, one_mulVec, sub_dotProduct, sub_eq_zero]
      conv_lhs => rw [← k, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        MatrixLinearNs2814.matrix_linear_mem_lem_2370 (L := D.L) h.2.1.1 (core_arithmetic_eq_lem_13728 h)]
    have y := a x D.y₀ (mem_connectedComponentIn D.mem)
    generalize (α - 1) *ᵥ x = c at z e y
    have p := D.mem.2.dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 c) fun q => z (funext fun i => Rat.cast_eq_zero.1 (congrFun q i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, show ad D.L ℝ D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 c = 0 from y,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, show matrix_linear_prop_of_prime_lem_26 c ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 c =
        ((c ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ c : ℚ) : ℝ) by simp [matrix_linear_mem_lem_2370, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct], e] at p
    simp at p
end PureShimura.PolynomialRingsNs526
