import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.CoreArithmetic.CoreArithmeticNs170MatrixEq1324
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 IsSumEqZeroPred4)
open PureShimura.MatrixLinearNs806.ArtinGaloisNs1886 (core_arithmetic_eq_lem_20128)
variable {D D' E : PolynomialRingsNs280} {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {β : CombinatoricsGraphNs978 D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {γ : matrixLinearDef_768 D.n}

def IsCoreArithmeticMemPred62 : Prop := ∀ (D : PolynomialRingsNs280), ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
theorem core_arithmetic_eq_lem_9512 (β : CombinatoricsGraphNs978 E.n D'.n ℚ) (α : CombinatoricsGraphNs978 D'.n D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (β * α) y = mvpoly_poly_eq_lem_4 β (mvpoly_poly_eq_lem_4 α y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 β α)).trans (mulVec_mulVec _ _ _).symm
theorem matrix_linear_ne_zero_lem_240 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D' := D) 1 y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem core_arithmetic_eq_lem_4192 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D' := D) (matrixMatrixDef_106 γ.1) y = arithmeticAction γ y := congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) y
theorem sum_mem_lem_286 {β : CombinatoricsGraphNs978 E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨combinatorics_graph_le_lem_412 h.1 h'.1, fun y m => (core_arithmetic_eq_lem_9512 β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem matrix_linear_iff_lem_1012 {m n : ℕ} {A : CombinatoricsGraphNs978 m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, matrixMatrixDef_106 B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem linear_recurrence_dvd_of_coprime_supp_lem {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem core_arithmetic_exists_lem_664 (h : ArtinGaloisNs3002 D D' d α) (p : 0 < N) (c : d ∣ N) : ArtinGaloisNs3002 D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨linear_recurrence_dvd_of_coprime_supp_lem (f i j).1 c, linear_recurrence_dvd_of_coprime_supp_lem (f i j).2 c⟩⟩⟩
theorem core_arithmetic_exists_lem_268 (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, ArtinGaloisNs3002 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := core_arithmetic_exists_lem_184 α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨matrix_linear_iff_lem_1012.2 ⟨A, e⟩ i j, matrix_linear_iff_lem_1012.2 ⟨B, e'⟩ i j⟩⟩
theorem core_arithmetic_exists_lem_1094 (h : ArtinGaloisNs3002 D D' d α) : ∃ β, ArtinGaloisNs3002 D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem core_arithmetic_exists_lem_394 (h : ArtinGaloisNs3002 D D' d α) : ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α := matrix_linear_iff_lem_1012.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem complex_analytic_prop_lem_10 {β : CombinatoricsGraphNs978 E.n D'.n ℚ} (h : ArtinGaloisNs3002 D D' d α) (h' : ArtinGaloisNs3002 D' E N β) : ∃ d, ArtinGaloisNs3002 D E d (β * α) :=
  let ⟨α', a, b, c⟩ := core_arithmetic_exists_lem_1094 h; let ⟨β', a', b', c'⟩ := core_arithmetic_exists_lem_1094 h'
  core_arithmetic_exists_lem_268 (sum_mem_lem_286 h.2.1 h'.2.1) (sum_mem_lem_286 a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem core_arithmetic_eq_lem_7758 (h : ArtinGaloisNs3002 D D' d α) : D.MatrixLinearNs62 D' α := by
  obtain ⟨β, -, a, b⟩ := core_arithmetic_exists_lem_1094 h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem core_arithmetic_exists_lem_762 (h : D.MatrixLinearNs62 D' α) : ∃ d, ArtinGaloisNs3002 D D' d α := by
  obtain ⟨β, a, b⟩ := complex_analytic_prop_lem_94 h.1 h.2.1
  refine core_arithmetic_exists_lem_268 h.2.2 ⟨matrix_linear_eq_lem_14086 h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (bij_subset_lem h).2 m
  exact ((core_arithmetic_eq_lem_9512 β α x).symm.trans (by rw [b, matrix_linear_ne_zero_lem_240])).symm.subst (motive := (· ∈ D.X)) k
theorem core_arithmetic_mem_lem_1012 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : MatrixLinearNs774 M γ.1 1 := (((card_abs_eq_lem_4 D M).1 γ).1 h).2
theorem core_arithmetic_exists_lem_1084 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (c : MatrixLinearNs774 M γ.1 1) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := Subgroup.subset_closure ⟨(((card_abs_eq_lem_4 D N).1 γ).1 h).1, c⟩
theorem core_arithmetic_exists_lem_732 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : ∃ d, ArtinGaloisNs3002 D D d (matrixMatrixDef_106 γ.1) := core_arithmetic_exists_lem_762 ((card_abs_eq_lem_4 D M).2 γ (((card_abs_eq_lem_4 D M).1 γ).1 h).1)
theorem artin_galois_le_lem_2804 {B : CoreArithmeticNs1920 D.n ℤ} (h : D.MatrixLinearNs62 D (matrixMatrixDef_106 B)) (c : MatrixLinearNs774 M B 1) : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := complex_analytic_prop_lem_94 h.1 rfl
  have k := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => matrix_eq_lem_362 ?_, ?_⟩, c⟩, rfl⟩
  · rw [matrix_eq_lem_1324, matrix_eq_lem_1324, core_arithmetic_eq_lem_19866, core_arithmetic_eq_lem_19866, matrix_linear_eq_of_matrix_lem_974]; exact h.2.2.1 _
  · rw [← WittSubspaceNs26.matrix_linear_eq_lem_8040]; exact (matrix_linear_mem_lem_14 D D _ h).1
theorem core_arithmetic_eq_lem_17386 {n : ℕ} {A B U : CoreArithmeticNs1920 n ℤ} (e : A * B = 1) (c : MatrixLinearNs774 M U 1) : MatrixLinearNs774 M (A * (U * B)) 1 := by
  simpa [e] using matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := A)) (matrix_dvd_lem_12 c (artin_galois_eq_lem_6518 (A := B)))
theorem abs_sum_mem_lem_20 {n : ℕ} {A : CoreArithmeticNs1920 n ℤ} (c : MatrixLinearNs774 M A 1) (e : ℕ) : MatrixLinearNs774 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact artin_galois_eq_lem_6518
  | succ e a => simpa [pow_succ] using matrix_dvd_lem_12 a c
theorem core_arithmetic_eq_lem_15830 {n : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (a : MatrixLinearNs774 M A 1) (c : MatrixLinearNs774 M (A * B) 1) : MatrixLinearNs774 M B 1 := by
  simpa using core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_dvd_lem_12 a (artin_galois_eq_lem_6518 (A := B)))) c
theorem card_sum_le_lem_134 {n : ℕ} (a : M ∈ IsSumEqZeroPred4 n p) (b : N ∈ IsSumEqZeroPred4 n p) : M * N ∈ IsSumEqZeroPred4 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem core_arithmetic_lt_lem_556 {n : ℕ} (a : M ∈ IsSumEqZeroPred4 n p) (j : ℕ) : M ^ j ∈ IsSumEqZeroPred4 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem card_prod_zmod_mem_lem (n : ℕ) (h : 0 < Q) : IsPrimeValExistsPred4 fun p _ => Q ∈ IsSumEqZeroPred4 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem nat_deg_exists_lem {n : ℕ} (hp : p.Prime) (a : M ∈ IsSumEqZeroPred4 n p) {A B : CoreArithmeticNs1920 n ℤ} (c : MatrixLinearNs774 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ MatrixLinearNs774 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (core_arithmetic_eq_lem_21510 (Dvd.intro_left _ rfl) c)
    have c' := matrix_norm_iff_of_prime_lem.1 (core_arithmetic_eq_lem_21510 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have matrix_linear_eq_lem_9940 : MatrixLinearNs774 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := matrix_norm_iff_of_prime_lem.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => abs_sum_mem_lem_20 (core_arithmetic_eq_lem_21510 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : CoreArithmeticNs1920 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact abs_sum_mem_lem_20 matrix_linear_eq_lem_9940 e i j)
        (by rw [pow_mul]; exact abs_sum_mem_lem_20 e2 _ i j)
theorem prime_exists_lem_40 {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.LinearRecurrenceNs6} {C' : D'.LinearRecurrenceNs6} {σ : ℂ ≃+* ℂ} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem core_arithmetic_ne_zero_lem_468 (m : C.SchemesCurvesNs244 σ y y' u) : CoreArithmeticNs3900 u := (C.wf _ _ _ _ m).2.2.2.1
theorem core_arithmetic_iff_lem_420 {n : ℕ} {u : ℕ → CoreArithmeticNs1920 n ℤ} (c : CoreArithmeticNs3900 u) (p : 0 < N) (d : M ∣ N) : MatrixLinearNs774 M (u M) 1 ↔ MatrixLinearNs774 M (u N) 1 :=
  ⟨core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (c M N p d)), core_arithmetic_dvd_lem_168 (c M N p d)⟩
theorem core_arithmetic_exists_lem_754 (m : C.SchemesCurvesNs244 σ y y' u) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : C.SchemesCurvesNs244 σ y (arithmeticAction γ y') fun N => γ.1 * u N := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u m).2.2.1 γ h).1
theorem core_arithmetic_exists_lem_518 {z : IsPolynomialRingsEqPred490 D.n ℝ} (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 σ y z u') :
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N) (β.1 * u N) := by
  simpa using (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ y y' u m).2.1 1 (one_mem _) z u' ((WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm ▸ m')
theorem tensor_liouville_iff_lem_72 (f : IsCoreArithmeticMemPred62) (m : C.SchemesCurvesNs244 σ y y' u) (m' : C.SchemesCurvesNs244 σ y y' u') (p : 0 < N) : MatrixLinearNs774 N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := core_arithmetic_exists_lem_518 m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem core_arithmetic_eq_lem_6782 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.SchemesCurvesNs244 σ y y' u) (c : MatrixLinearNs774 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (core_arithmetic_eq_lem_20128 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem core_arithmetic_exists_lem_942 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (core_arithmetic_eq_lem_6782 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using core_arithmetic_exists_lem_754 m (core_arithmetic_le_lem_6248 d a), by simpa using matrix_dvd_lem_12 (core_arithmetic_mem_lem_1012 a) c⟩
end PureShimura.MatrixLinearNs832.Q
