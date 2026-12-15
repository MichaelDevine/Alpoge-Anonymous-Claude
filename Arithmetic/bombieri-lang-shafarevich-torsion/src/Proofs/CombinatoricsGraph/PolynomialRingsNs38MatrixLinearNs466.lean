import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.PolynomialRingsNs38TensorLiouville2
import Proofs.PolynomialRings.MatrixLinearNs352Mono
set_option autoImplicit false

namespace ProjectiveVarieties.E.PolynomialRingsNs38
open NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm
variable {K : Type} [Field K] [NumberField K]
def MatrixLinearNs466 (H : ℝ) (k : ℕ) (x : K) : Prop := PolynomialRingsNs10 (IsMvpolyPolyCardExistsPred10 k (finrank ℚ K) H) x

section
variable (matrixLinearDef_486 : IsLogExpLePred10) {H : ℝ} (H1 : 1 ≤ H) {a b : ℕ} {x y : K}
include matrixLinearDef_486 H1
theorem mono (h : MatrixLinearNs466 H a x) (l : a ≤ b) : MatrixLinearNs466 H b x := MatrixLinearNs352.mono h ((matrixLinearDef_486 a b _ _ 0 H H finrank_pos H1).2.2.1 l le_rfl le_rfl)
theorem mul (h : MatrixLinearNs466 H a x) (k : MatrixLinearNs466 H b y) : MatrixLinearNs466 H (a + b + 1) (x * y) := MatrixLinearNs352.mono (MatrixLinearNs352.mul h k) (matrixLinearDef_486 a b _ 0 0 H H finrank_pos H1).2.2.2.1
theorem suppSumProdDef (a : ℕ) : 1 ≤ IsMvpolyPolyCardExistsPred10 a (finrank ℚ K) H := H1.trans (matrixLinearDef_486 a 0 _ 0 0 H H finrank_pos H1).1
theorem add (h : MatrixLinearNs466 H a x) (k : MatrixLinearNs466 H b y) : MatrixLinearNs466 H (a + b + 4) (x + y) := by
  have p := (matrixLinearDef_486 a b _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  have q : (2 : ℝ) ≤ IsMvpolyPolyCardExistsPred10 2 (finrank ℚ K) H := by exact_mod_cast (matrixLinearDef_486 0 0 _ 0 2 H H finrank_pos H1).2.1
  have r := (matrixLinearDef_486 (a + b + 1) 2 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  rw [show a + b + 1 + 2 + 1 = a + b + 4 from rfl] at r
  exact MatrixLinearNs352.mono (MatrixLinearNs352.add h k) ((mul_le_mul p q zero_le_two (zero_le_one.trans (suppSumProdDef matrixLinearDef_486 H1 (a + b + 1)))).trans r)
theorem core_arithmetic_eq_lem_90 (h : MatrixLinearNs466 H a x) (x0 : x ≠ 0) : MatrixLinearNs466 H (a + 4) x⁻¹ := by
  refine MatrixLinearNs352.mono (MatrixLinearNs352.core_arithmetic_eq_lem_90 le_rfl h x0) ((pow_le_pow_right₀ (suppSumProdDef matrixLinearDef_486 H1 a) (show _ ≤ finrank ℚ K * 3 by have := finrank_pos (R := ℚ) (M := K); omega)).trans ?_)
  rw [pow_mul]
  have p := (matrixLinearDef_486 a 0 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.2.1
  have q := (matrixLinearDef_486 (a + 1) 0 _ 0 3 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.1
  rw [show a + 1 + 3 = a + 4 from rfl] at q
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (suppSumProdDef matrixLinearDef_486 H1 a)) _) p 3).trans q
theorem finrank_le_lem_38 (h : PolynomialRingsNs56 (IsMvpolyPolyCardExistsPred10 a (finrank ℚ K) H) x) : MatrixLinearNs466 H a x := ⟨⟨1, one_pos, by simpa using suppSumProdDef matrixLinearDef_486 H1 a, by simpa using h.1⟩, h.2⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 {t : ℕ} (h : (t : ℝ) ≤ IsMvpolyPolyCardExistsPred10 a (finrank ℚ K) H) : MatrixLinearNs466 H a (t : K) := finrank_le_lem_38 matrixLinearDef_486 H1 ⟨MatrixLinearNs352.polynomial_rings_eq_of_mvpoly_poly_lem_4 t, fun ι => by simpa using h⟩
theorem polynomial_rings_eq_lem_776 (a : ℕ) : MatrixLinearNs466 H a (0 : K) := by simpa using polynomial_rings_eq_of_mvpoly_poly_lem_4 (K := K) (t := 0) matrixLinearDef_486 H1 (by simpa using zero_le_one.trans (suppSumProdDef matrixLinearDef_486 H1 a))
theorem mvpoly_poly_eq_lem (a : ℕ) : MatrixLinearNs466 H a (1 : K) := by simpa using polynomial_rings_eq_of_mvpoly_poly_lem_4 (K := K) (t := 1) matrixLinearDef_486 H1 (by simpa using suppSumProdDef matrixLinearDef_486 H1 a)
omit matrixLinearDef_486 H1 in
theorem mvpoly_poly_eq_lem_14 (h : MatrixLinearNs466 H a x) : MatrixLinearNs466 H a (-x) := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, by simpa using q.2.2.neg⟩, fun ι => by simpa using h.2 ι⟩
theorem core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, MatrixLinearNs466 H a (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : MatrixLinearNs466 H (n * (a + 4)) (∑ i, f i) := by
  refine mono matrixLinearDef_486 H1 (a := (Finset.univ : Finset ι).card * (a + 4)) ?_ (Nat.mul_le_mul_right _ c)
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact polynomial_rings_eq_lem_776 matrixLinearDef_486 H1 _
  | cons i s m k => rw [Finset.sum_cons, Finset.card_cons]; exact mono matrixLinearDef_486 H1 (add matrixLinearDef_486 H1 (h i) k) (le_of_eq (by ring))
theorem sum_prod_mem_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, MatrixLinearNs466 H 0 (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : MatrixLinearNs466 H n (∏ i, f i) := by
  refine mono matrixLinearDef_486 H1 (a := (Finset.univ : Finset ι).card) ?_ c
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact mvpoly_poly_eq_lem matrixLinearDef_486 H1 _
  | cons i s m k => rw [Finset.prod_cons, Finset.card_cons]; exact mono matrixLinearDef_486 H1 (mul matrixLinearDef_486 H1 (h i) k) (le_of_eq (by ring))
theorem det {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ K) (h : ∀ i j, MatrixLinearNs466 H 0 (A i j)) {n : ℕ} (c : Fintype.card μ ≤ n) : MatrixLinearNs466 H (n.factorial * (n + 4)) A.det := by
  rw [Matrix.det_apply]
  refine core_arithmetic_prop_lem_8 matrixLinearDef_486 H1 (fun σ => ?_) (by rw [Fintype.card_perm]; exact Nat.factorial_le c)
  have p := sum_prod_mem_of_mvpoly_poly_lem matrixLinearDef_486 H1 (fun i => h (σ i) i) c
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact mvpoly_poly_eq_lem_14 p

theorem suppCoeffDef {c : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, PolynomialRingsNs56 (D * IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {ι : Type} [Fintype ι] (d : ι → K) {M n : ℕ} (M0 : 0 < M)
    (cn : Fintype.card ι ≤ n) (s : ∀ i, MatrixLinearNs466 H a (d i)) (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i, d i ∈ O) ∧ ∃ i, O.valuation (d i) = 1) :
    ∃ y : ι → K, ∑ i, y i * d i = 1 ∧ ∀ i, MatrixLinearNs466 H ((n + 2) * (2 * a + c + 20)) (y i) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → y i ∈ O := by
  classical
  obtain ⟨i₀, z⟩ := (h ⊤ (((⊤ : ValuationSubring K).valuation_eq_one_iff ⟨M, trivial⟩).1 (IsUnit.of_mul_eq_one ⟨(M : K)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 M0.ne')))))).2
  have z : d i₀ ≠ 0 := fun e => by simp [e] at z
  have sum_eq_lem_636 := core_arithmetic_eq_lem_90 matrixLinearDef_486 H1 (s i₀) z
  obtain ⟨D, CoreArithmeticNs646, complex_analytic_eq_lem_248, u⟩ := sum_eq_lem_636.1
  obtain ⟨t, k, y, t0, coreArithmeticDef_2268, ⟨t', core_arithmetic_eq_lem_10966⟩, e⟩ := tensor_liouville_prop_lem_2 d i₀ CoreArithmeticNs646 ⟨_, u⟩ (inv_mul_cancel_right₀ z _) fun O o => (h O o).2
  choose q hq using red D CoreArithmeticNs646
  have MatrixLinearNs2180 : (t : K) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  have st : MatrixLinearNs466 H (a + 4) (t : K) := polynomial_rings_eq_of_mvpoly_poly_lem_4 matrixLinearDef_486 H1 ((Nat.cast_le.2 coreArithmeticDef_2268).trans complex_analytic_eq_lem_248)
  let r : ι → K := fun i => ((y i - D * q (y i) : 𝓞 K) : K)
  have sr : ∀ i, MatrixLinearNs466 H (a + 4 + c + 1) (r i) := fun i => finrank_le_lem_38 matrixLinearDef_486 H1 ⟨(hq _).1, fun ι => ((hq _).2 ι).trans
    ((mul_le_mul_of_nonneg_right complex_analytic_eq_lem_248 (zero_le_one.trans (suppSumProdDef matrixLinearDef_486 H1 c))).trans (matrixLinearDef_486 _ c _ 0 0 H H finrank_pos H1).2.2.2.1)⟩
  have matrix_linear_eq_lem_2540 := mul matrixLinearDef_486 H1 (add matrixLinearDef_486 H1 st (mvpoly_poly_eq_lem_14 (core_arithmetic_prop_lem_8 matrixLinearDef_486 H1 (fun i => mul matrixLinearDef_486 H1 (sr i) (s i)) cn))) sum_eq_lem_636
  refine ⟨fun i => (t : K)⁻¹ * (r i + if i = i₀ then (t + -∑ i, r i * d i) * (d i₀)⁻¹ else 0), ?_, fun i => ⟨?_, fun O o => mul_mem ?_ (add_mem (int O _) ?_)⟩⟩
  · simp only [mul_assoc, add_mul (r _), ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    field_simp
    ring
  · refine mono matrixLinearDef_486 H1 (mul matrixLinearDef_486 H1 (core_arithmetic_eq_lem_90 matrixLinearDef_486 H1 st MatrixLinearNs2180) (add matrixLinearDef_486 H1 (sr i) (b := a + 4 + n * (a + 4 + c + 1 + a + 1 + 4) + 4 + (a + 4) + 1) ?_)) (by nlinarith)
    split_ifs
    exacts [matrix_linear_eq_lem_2540, polynomial_rings_eq_lem_776 matrixLinearDef_486 H1 _]
  · have m : (t : K) * t' = M ^ k := by exact_mod_cast core_arithmetic_eq_lem_10966.symm
    rw [show (t : K)⁻¹ = t' * (M : K)⁻¹ ^ k by rw [inv_pow, ← m, mul_inv, mul_left_comm, mul_inv_cancel₀ fun e => pow_ne_zero k (Nat.cast_ne_zero.2 M0.ne') (by rw [← m, e, mul_zero]), mul_one]]
    exact mul_mem (natCast_mem O _) (pow_mem (by rw [← O.valuation_le_one_iff, map_inv₀, o, inv_one]) k)
  · split_ifs
    · rw [show (t + -∑ i, r i * d i) * (d i₀)⁻¹ = D * (d i₀)⁻¹ * ∑ i, q (y i) * d i by
        rw [← e, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [r]; push_cast; ring]
      exact mul_mem (int O ⟨_, u⟩) (sum_mem fun i _ => mul_mem (int O _) ((h O o).1 i))
    · exact zero_mem _

theorem ideal_exists_of_prime_lem {c σ : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, PolynomialRingsNs56 (D * IsMvpolyPolyCardExistsPred10 c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (A : Matrix μ ν K) {M : ℕ} (cs : Fintype.card μ + Fintype.card ν ≤ σ) (M0 : 0 < M) (s : ∀ i j, MatrixLinearNs466 H 0 (A i j))
    (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) : ∃ B : Matrix ν μ K, A * B = 1 ∧ ∀ i j,
      MatrixLinearNs466 H ((σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5)) (B i j) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → B i j ∈ O := by
  classical
  have cm : Fintype.card μ ≤ σ := by omega
  have cn : Fintype.card (μ → ν) ≤ (σ + 1) ^ σ := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos cm)
  obtain ⟨y, e, hy⟩ := suppCoeffDef matrixLinearDef_486 H1 red (fun I : μ → ν => (A.submatrix id I).det) M0 cn (fun I => det matrixLinearDef_486 H1 _ (fun i j => s _ _) cm) fun O o => ⟨fun I => matrixLinearDef_510 O _ fun i j => (h O o).1 _ _, (h O o).2⟩
  refine ⟨∑ I, y I • ((1 : Matrix ν ν K).submatrix id I * (A.submatrix id I).adjugate), ?_, fun i j => ?_⟩
  · rw [Matrix.mul_sum, ← one_smul K (1 : Matrix μ μ K), ← e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, show A * (1 : Matrix ν ν K).submatrix id I = A.submatrix id I by ext; simp [Matrix.mul_apply, Matrix.one_apply], Matrix.mul_adjugate, mul_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.adjugate_apply, Matrix.submatrix_apply, Matrix.one_apply]
  refine ⟨core_arithmetic_prop_lem_8 matrixLinearDef_486 H1 (a := _ + _ + 1) (fun I => mul matrixLinearDef_486 H1 (hy I).1 (core_arithmetic_prop_lem_8 matrixLinearDef_486 H1 (a := _ + 1) (fun k => ?_) cm)) cn, fun O o => sum_mem fun I _ => mul_mem ((hy I).2 O o) (sum_mem fun k _ => mul_mem ?_
    (matrixLinearDef_510 O _ (matrix_eq_lem_724 (· ∈ O) O.zero_mem O.one_mem _ (fun _ _ => (h O o).1 _ _) _ _)))⟩
  · refine mono matrixLinearDef_486 H1 (mul matrixLinearDef_486 H1 (a := 0) ?_ (det matrixLinearDef_486 H1 _ (matrix_eq_lem_724 (MatrixLinearNs466 H 0) (polynomial_rings_eq_lem_776 matrixLinearDef_486 H1 0) (mvpoly_poly_eq_lem matrixLinearDef_486 H1 0) (A.submatrix id I) (fun _ _ => s _ _) j k) cm)) (by omega)
    split_ifs
    exacts [mvpoly_poly_eq_lem matrixLinearDef_486 H1 0, polynomial_rings_eq_lem_776 matrixLinearDef_486 H1 0]
  · split_ifs
    exacts [O.one_mem, O.zero_mem]
end

theorem computable_eq_lem_48 (k : IsComputableEqPred14) (c : ℕ) : Computable fun σ : ℕ => (σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5) := by
  have A := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).1
  have M := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).2.1
  have p : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((k _ _).1 Primrec.succ Primrec.id).2.2.1
  have f : Primrec fun σ : ℕ => σ.factorial * (σ + 4) := M ((k _ _).1 Primrec.id Primrec.id).2.2.2 (A Primrec.id (.const 4))
  exact (M p (A (A (M (A p (.const 2)) (A (A (M (.const 2) f) (.const c)) (.const 20))) (M Primrec.id (A f (.const 5)))) (.const 5))).to_comp
end ProjectiveVarieties.E.PolynomialRingsNs38

namespace ProjectiveVarieties.E
open NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

theorem discr_abs_le_lem_8 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IdealDiscrFinrankStruct → IsDiscrFinrankMatrixExistsPred6 := by
  rintro - e ⟨c, hc⟩
  refine ⟨_, PolynomialRingsNs38.computable_eq_lem_48 e.val_fld_2690 c, fun σ μ ν K _ _ _ _ _ A M H cs M0 H1 s h => ?_⟩
  have d : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have CoreArithmeticNs3954 : 1 ≤ H * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le H1 d
  refine PolynomialRingsNs38.ideal_exists_of_prime_lem e.val_fld_5762 CoreArithmeticNs3954 (fun D CoreArithmeticNs646 y => ((hc K D CoreArithmeticNs646).2 y).imp fun z q => ⟨q.1, fun ι => (q.2 ι).trans (mul_le_mul_of_nonneg_left ?_ D.cast_nonneg)⟩) A cs M0
    (fun i j => MatrixLinearNs352.mono (s i j) ((le_mul_of_one_le_right (zero_le_one.trans H1) d).trans (e.val_fld_5762 0 0 _ 0 0 _ 0 finrank_pos CoreArithmeticNs3954).1)) h
  exact (e.val_fld_5762 c c _ _ 0 _ _ finrank_pos d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (zero_le_one.trans d) H1)
end ProjectiveVarieties.E
