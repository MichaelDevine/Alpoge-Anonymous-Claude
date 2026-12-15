import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.MatrixLinearNs2372ProdExists4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L
variable {n m k N : ℕ}

open TensorProduct in
theorem core_arithmetic_eq_lem_236 (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure IsSumExistsPred34 where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem core_arithmetic_eq_lem_9348 : Nonempty IsSumExistsPred34 := by
  obtain ⟨A, _, _, f, h⟩ := core_arithmetic_eq_lem_236 (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def MatrixLinearNs2008 : Type := core_arithmetic_eq_lem_9348.some.A
instance : CommRing MatrixLinearNs2008 := core_arithmetic_eq_lem_9348.some.r
instance : Algebra ℚ MatrixLinearNs2008 := core_arithmetic_eq_lem_9348.some.a
def hat : (ℕ → ℤ) →+* MatrixLinearNs2008 := core_arithmetic_eq_lem_9348.some.h
theorem matrix_linear_mem_lem_1776 (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (core_arithmetic_eq_lem_9348.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem matrix_linear_ne_zero_lem_38 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (core_arithmetic_eq_lem_9348.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial MatrixLinearNs2008 := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from matrix_linear_ne_zero_lem_38 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem core_arithmetic_eq_lem_4324 (a : ℤ) : hat (fun _ => a) = algebraMap ℚ MatrixLinearNs2008 a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev CombinatoricsGraphNs978 (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev matrixMatrixDef_106 (A : CombinatoricsGraphNs978 m n ℤ) : CombinatoricsGraphNs978 m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : CombinatoricsGraphNs978 m n ℤ}
theorem matrix_norm_iff_of_prime_lem : MatrixLinearNs774 N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem artin_galois_eq_lem_6518 : MatrixLinearNs774 N A A := matrix_norm_iff_of_prime_lem.2 rfl
theorem matrix_eq_lem_450 (h : MatrixLinearNs774 N A B) : MatrixLinearNs774 N B A := matrix_norm_iff_of_prime_lem.2 (matrix_norm_iff_of_prime_lem.1 h).symm
theorem core_arithmetic_dvd_lem_168 (h : MatrixLinearNs774 N A B) (h' : MatrixLinearNs774 N B C) : MatrixLinearNs774 N A C := matrix_norm_iff_of_prime_lem.2 ((matrix_norm_iff_of_prime_lem.1 h).trans (matrix_norm_iff_of_prime_lem.1 h'))
theorem matrix_dvd_lem_12 {A' B' : CombinatoricsGraphNs978 n k ℤ} (h : MatrixLinearNs774 N A B) (h' : MatrixLinearNs774 N A' B') : MatrixLinearNs774 N (A * A') (B * B') := matrix_norm_iff_of_prime_lem.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, matrix_norm_iff_of_prime_lem.1 h, matrix_norm_iff_of_prime_lem.1 h'])
theorem core_arithmetic_eq_lem_21510 {N' : ℕ} (d : N ∣ N') (h : MatrixLinearNs774 N' A B) : MatrixLinearNs774 N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem core_arithmetic_dvd_lem_190 (h : MatrixLinearNs774 N A B) (a : IsPolynomialRingsEqPred490 n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def CoreArithmeticNs3900 (u : ℕ → CombinatoricsGraphNs978 m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (u N) (u N')
def artinGaloisDef_8 (u : ℕ → CombinatoricsGraphNs978 m n ℤ) : CombinatoricsGraphNs978 m n MatrixLinearNs2008 := (Matrix.of fun i j N => u N i j).map hat
def core_arithmetic_eq_lem_15176 (x : ℕ → IsPolynomialRingsEqPred490 n ℤ) : IsPolynomialRingsEqPred490 n MatrixLinearNs2008 := hat ∘ fun i N => x N i
def injDef_100 : CombinatoricsGraphNs978 m n ℚ →ₗ[ℚ] CombinatoricsGraphNs978 m n MatrixLinearNs2008 := (Algebra.linearMap ℚ MatrixLinearNs2008).mapMatrix
def matrix_linear_prop_lem_860 : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n MatrixLinearNs2008 := (Algebra.linearMap ℚ MatrixLinearNs2008).compLeft (Fin n)
variable {u v : ℕ → CombinatoricsGraphNs978 m n ℤ}
theorem CoreArithmeticNs3900.const (A : CombinatoricsGraphNs978 m n ℤ) : CoreArithmeticNs3900 fun _ => A := fun _ _ _ _ => artin_galois_eq_lem_6518
theorem CoreArithmeticNs3900.mul {w : ℕ → CombinatoricsGraphNs978 n k ℤ} (a : CoreArithmeticNs3900 u) (b : CoreArithmeticNs3900 w) : CoreArithmeticNs3900 fun N => u N * w N :=
  fun N N' p d => matrix_dvd_lem_12 (a N N' p d) (b N N' p d)
theorem CoreArithmeticNs3900.core_arithmetic_prop_lem_12 (a : CoreArithmeticNs3900 u) (b : CoreArithmeticNs3900 v) : CoreArithmeticNs3900 fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem matrix_eq_lem_62 (u : ℕ → CombinatoricsGraphNs978 m n ℤ) (w : ℕ → CombinatoricsGraphNs978 n k ℤ) : artinGaloisDef_8 (fun N => u N * w N) = artinGaloisDef_8 u * artinGaloisDef_8 w := by
  rw [artinGaloisDef_8, artinGaloisDef_8, artinGaloisDef_8, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem matrix_eq_lem_784 (u v : ℕ → CombinatoricsGraphNs978 m n ℤ) : artinGaloisDef_8 (fun N => u N - v N) = artinGaloisDef_8 u - artinGaloisDef_8 v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem core_arithmetic_eq_of_matrix_lem_304 (A : CombinatoricsGraphNs978 m n ℤ) : artinGaloisDef_8 (fun _ => A) = injDef_100 (matrixMatrixDef_106 A) := Matrix.ext fun i j => core_arithmetic_eq_lem_4324 (A i j)
theorem matrix_inj_eq_lem_12 (h : ∀ N, 0 < N → MatrixLinearNs774 N (u N) (v N)) : artinGaloisDef_8 u = artinGaloisDef_8 v :=
  sub_eq_zero.1 ((matrix_eq_lem_784 u v).symm.trans (Matrix.ext fun i j => matrix_linear_mem_lem_1776 _ fun N p => h N p i j))
theorem matrix_zmod_iff_lem_18 (a : CoreArithmeticNs3900 u) (b : CoreArithmeticNs3900 v) : (∀ N, 0 < N → MatrixLinearNs774 N (u N) (v N)) ↔ artinGaloisDef_8 u = artinGaloisDef_8 v :=
  ⟨matrix_inj_eq_lem_12, fun h N p i j => matrix_linear_ne_zero_lem_38 (fun N => (u N - v N) i j) (fun N N' p d => a.core_arithmetic_prop_lem_12 b N N' p d i j)
    (congrFun₂ ((matrix_eq_lem_784 u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem matrix_linear_prop_lem_876 (u : ℕ → CombinatoricsGraphNs978 m n ℤ) (x : ℕ → IsPolynomialRingsEqPred490 n ℤ) : core_arithmetic_eq_lem_15176 (fun N => u N *ᵥ x N) = artinGaloisDef_8 u *ᵥ core_arithmetic_eq_lem_15176 x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem core_arithmetic_lt_lem_294 (a : IsPolynomialRingsEqPred490 n ℤ) : core_arithmetic_eq_lem_15176 (fun _ => a) = matrix_linear_prop_lem_860 (submoduleDef_248 a) := funext fun i => core_arithmetic_eq_lem_4324 (a i)
theorem core_arithmetic_iff_lem_90 {x y : ℕ → IsPolynomialRingsEqPred490 n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : core_arithmetic_eq_lem_15176 x = core_arithmetic_eq_lem_15176 y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (matrix_linear_mem_lem_1776 _ fun N p => h N p i))
theorem core_arithmetic_iff_lem_640 (c : CoreArithmeticNs3900 u) {a : IsPolynomialRingsEqPred490 n ℤ} {b : IsPolynomialRingsEqPred490 m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 (submoduleDef_248 a) = matrix_linear_prop_lem_860 (submoduleDef_248 b) := by
  rw [← core_arithmetic_lt_lem_294, ← core_arithmetic_lt_lem_294, ← matrix_linear_prop_lem_876]
  exact ⟨core_arithmetic_iff_lem_90, fun h N p i => matrix_linear_ne_zero_lem_38 (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using core_arithmetic_dvd_lem_190 (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem mvpoly_poly_iff_lem_62 : submoduleDef_248 (0 : IsPolynomialRingsEqPred490 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem matrix_inj_eq_lem_4 : Function.Injective (submoduleDef_248 : IsPolynomialRingsEqPred490 n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem matrix_linear_eq_of_matrix_lem_974 (A : CombinatoricsGraphNs978 m n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : submoduleDef_248 (A *ᵥ a) = matrixMatrixDef_106 A *ᵥ submoduleDef_248 a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem abs_eq_zero_lem_274 (c : CoreArithmeticNs3900 u) {a : IsPolynomialRingsEqPred490 n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 (submoduleDef_248 a) = 0 := by
  have := core_arithmetic_iff_lem_640 c (a := a) (b := 0)
  simpa only [sub_zero, mvpoly_poly_iff_lem_62, map_zero] using this
theorem matrix_linear_eq_of_matrix_lem_1010 (α : CombinatoricsGraphNs978 m n ℚ) (β : CombinatoricsGraphNs978 n k ℚ) : injDef_100 (α * β) = injDef_100 α * injDef_100 β := Matrix.map_mul (f := algebraMap ℚ MatrixLinearNs2008)
theorem matrix_eq_lem_186 : injDef_100 (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ MatrixLinearNs2008)) (map_one (algebraMap ℚ MatrixLinearNs2008))
theorem core_arithmetic_eq_lem_19852 : artinGaloisDef_8 (fun _ => (1 : CoreArithmeticNs1920 n ℤ)) = 1 := by rw [core_arithmetic_eq_of_matrix_lem_304, matrixMatrixDef_106, Matrix.map_one _ Int.cast_zero Int.cast_one, matrix_eq_lem_186]
theorem inj_eq_lem_20 (α : CombinatoricsGraphNs978 m n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : injDef_100 α *ᵥ matrix_linear_prop_lem_860 x = matrix_linear_prop_lem_860 (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ MatrixLinearNs2008).map_mulVec α x i).symm
theorem core_arithmetic_eq_lem_23236 : Function.Injective (matrix_linear_prop_lem_860 : IsPolynomialRingsEqPred490 n ℚ → IsPolynomialRingsEqPred490 n MatrixLinearNs2008) :=
  fun _ _ h => funext fun i => (algebraMap ℚ MatrixLinearNs2008).injective (congrFun h i)
theorem inj_tot_deg_eq_lem : Function.Injective (injDef_100 : CombinatoricsGraphNs978 m n ℚ → CombinatoricsGraphNs978 m n MatrixLinearNs2008) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ MatrixLinearNs2008).injective (congrFun₂ h i j)
theorem core_arithmetic_exists_lem_698 (j : Fin n) : matrix_linear_prop_lem_860 (submoduleDef_248 (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [matrix_linear_prop_lem_860, submoduleDef_248, h]
theorem matrix_linear_prop_lem_304 (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ MatrixLinearNs2008 q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, core_arithmetic_eq_lem_4324, core_arithmetic_eq_lem_4324, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := matrix_linear_ne_zero_lem_38 _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem matrix_linear_exists_of_coprime_lem_2 (c : CoreArithmeticNs3900 u) {β : CombinatoricsGraphNs978 m n ℚ} (h : artinGaloisDef_8 u = injDef_100 β) : ∃ B, β = matrixMatrixDef_106 B := by
  choose B e using fun i j => matrix_linear_prop_lem_304 (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem core_arithmetic_exists_lem_38 (c : CoreArithmeticNs3900 u) {a : IsPolynomialRingsEqPred490 n ℤ} {b : IsPolynomialRingsEqPred490 m ℚ} (h : artinGaloisDef_8 u *ᵥ matrix_linear_prop_lem_860 (submoduleDef_248 a) = matrix_linear_prop_lem_860 b) : ∃ B, b = submoduleDef_248 B := by
  rw [← core_arithmetic_lt_lem_294, ← matrix_linear_prop_lem_876] at h
  choose B e using fun i => matrix_linear_prop_lem_304 (fun N => (u N *ᵥ a) i) (fun N N' p d => core_arithmetic_dvd_lem_190 (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem matrix_linear_eq_of_ideal_lem {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem core_arithmetic_exists_lem_586 (x : IsPolynomialRingsEqPred490 n ℚ) (x' : IsPolynomialRingsEqPred490 m ℚ) : ∃ (d : ℕ) (A : IsPolynomialRingsEqPred490 n ℤ) (A' : IsPolynomialRingsEqPred490 m ℤ), 0 < d ∧ submoduleDef_248 A = (d : ℚ) • x ∧
    submoduleDef_248 A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := MatrixLinearNs2372.PolynomialRingsNs244.prod_exists_lem_4 (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem core_arithmetic_exists_lem_184 (α β : CombinatoricsGraphNs978 m n ℚ) : ∃ (d : ℕ) (A B : CombinatoricsGraphNs978 m n ℤ), 0 < d ∧ matrixMatrixDef_106 A = (d : ℚ) • α ∧ matrixMatrixDef_106 B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := MatrixLinearNs2372.PolynomialRingsNs244.prod_exists_lem_4 (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end PureShimura.MatrixLinearNs806
