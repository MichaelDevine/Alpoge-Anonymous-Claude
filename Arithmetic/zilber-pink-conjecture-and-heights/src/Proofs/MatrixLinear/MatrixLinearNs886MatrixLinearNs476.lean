import Proofs.MatrixLinear.MatrixLinearNs2106MatrixSumEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.MatrixLinearNs886
open Matrix PureShimura.L PureShimura.CoreArithmeticNs1734.MatrixLinearNs2106 Polynomial
open PureShimura.MatrixLinearNs1452.MatrixLinearNs1444 (abs_exists_lem_232 sum_eq_lem_1124)
open IsNilpotent (exp)
variable {n ρ : ℕ} {L : MatrixMatrixSumStruct n} {R : Type} [CommRing R]
section
variable {V A : Type} [AddCommGroup V] [Module R V] [Ring A] [Algebra R A] {Φ : A →ₗ[R] Module.End R V}
variable (Φ) in
structure MatrixLinearNs476 : Prop where
  one : Φ 1 = 1
  mul : ∀ {a b}, Commute a b → Φ (a * b) = Φ a * Φ b
theorem MatrixLinearNs476.pow (h : MatrixLinearNs476 Φ) (a) (k : ℕ) : Φ (a ^ k) = Φ a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, pow_succ, h.mul ((Commute.refl a).pow_left k), ih]
theorem MatrixLinearNs476.witt_subspace_exists_lem_2 (h : MatrixLinearNs476 Φ) {a} (n : IsNilpotent a) : IsNilpotent (Φ a) := n.imp fun k e => by rw [← h.pow, e, map_zero]
variable [Module ℚ A] [Module ℚ (Module.End R V)]
theorem MatrixLinearNs476.ex (h : MatrixLinearNs476 Φ) {a} (n : IsNilpotent a) : Φ (exp a) = exp (Φ a) := by
  obtain ⟨k, e⟩ := n
  rw [IsNilpotent.exp_eq_sum e, IsNilpotent.exp_eq_sum (k := k) (by rw [← h.pow, e, map_zero]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_rat_smul, h.pow]
theorem matrix_linear_eq_lem_4852 {a b : Module.End R V} (c : Commute a b) (sum_le_lem_288 : IsNilpotent a) (nb : IsNilpotent b) {β : V}
    (h : exp a β = exp b β) : a β = b β := by
  have polynomial_rings_not_lem_24 := c.isNilpotent_sub sum_le_lem_288 nb
  rw [← add_sub_cancel b a, IsNilpotent.exp_add_of_commute (c.symm.sub_right rfl) nb polynomial_rings_not_lem_24, Module.End.mul_apply] at h
  replace h := ((Module.End.isUnit_iff _).1 nb.isUnit_exp).1 h
  obtain ⟨d, e, k⟩ := sum_eq_lem_1124 polynomial_rings_not_lem_24
  rw [e, mul_assoc, (k _ rfl).eq, ← mul_assoc, add_assoc, ← one_add_mul, LinearMap.add_apply, Module.End.one_apply, add_eq_left] at h
  exact sub_eq_zero.1 (((Module.End.isUnit_iff _).1 ((k _ rfl).isNilpotent_mul_right polynomial_rings_not_lem_24).isUnit_one_add).1
    (h.trans (map_zero _).symm) : (a - b) β = 0)
end
abbrev CoreArithmeticNs632 (n : ℕ) (R : Type) [CommRing R] := IsPolynomialRingsEqPred490 n R →ₗ[R] CoreArithmeticNs1920 n R
def matrixLinearDef_444 : CoreArithmeticNs1920 n R →ₗ[R] Module.End R (CoreArithmeticNs632 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulLeft R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def submodule_iff_lem_122 : CoreArithmeticNs1920 n R →ₗ[R] Module.End R (CoreArithmeticNs632 n R) := LinearMap.mk₂ R (fun A β => LinearMap.mulRight R A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def matrix_linear_mem_lem_2048 : CoreArithmeticNs1920 n R →ₗ[R] Module.End R (CoreArithmeticNs632 n R) := LinearMap.mk₂ R (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem matrix_linear_eq_lem_11476 (A : CoreArithmeticNs1920 n R) (β x) : matrixLinearDef_444 A β x = A * β x := rfl
theorem matrix_linear_eq_lem_4584 (A : CoreArithmeticNs1920 n R) (β x) : submodule_iff_lem_122 A β x = β x * A := rfl
theorem matrix_linear_eq_lem_1124 (A : CoreArithmeticNs1920 n R) (β x) : matrix_linear_mem_lem_2048 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem matrix_linear_eq_lem_4300 {a b : Module.End R (CoreArithmeticNs632 n R)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem combinatoricsGraphDef_230 : MatrixLinearNs476 (matrixLinearDef_444 (n := n) (R := R)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_11476, one_mul]; rfl, fun _ => matrix_linear_eq_lem_4300 fun _ _ => by
  simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, mul_assoc]⟩
theorem matrix_linear_eq_lem_12936 : MatrixLinearNs476 (submodule_iff_lem_122 (n := n) (R := R)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_4584, mul_one]; rfl, fun c => matrix_linear_eq_lem_4300 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_linear_eq_lem_4584, mul_assoc]⟩
theorem matrix_linear_eq_lem_5414 : MatrixLinearNs476 (matrix_linear_mem_lem_2048 (n := n) (R := R)) := ⟨matrix_linear_eq_lem_4300 fun _ _ => by rw [matrix_linear_eq_lem_1124, one_mulVec]; rfl, fun c => matrix_linear_eq_lem_4300 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrix_linear_eq_lem_1124, mulVec_mulVec]⟩
theorem matrix_linear_eq_lem_11604 (a b : CoreArithmeticNs1920 n R) : Commute (matrixLinearDef_444 a) (matrix_linear_mem_lem_2048 b) :=
  show matrixLinearDef_444 a * matrix_linear_mem_lem_2048 b = matrix_linear_mem_lem_2048 b * matrixLinearDef_444 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124]
theorem matrix_linear_eq_lem_10508 (a b : CoreArithmeticNs1920 n R) : Commute (matrixLinearDef_444 a) (submodule_iff_lem_122 b) :=
  show matrixLinearDef_444 a * submodule_iff_lem_122 b = submodule_iff_lem_122 b * matrixLinearDef_444 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_4584, mul_assoc]
theorem det_exists_lem_38 (a b : CoreArithmeticNs1920 n R) : Commute (matrix_linear_mem_lem_2048 a) (submodule_iff_lem_122 b) :=
  show matrix_linear_mem_lem_2048 a * submodule_iff_lem_122 b = submodule_iff_lem_122 b * matrix_linear_mem_lem_2048 a from matrix_linear_eq_lem_4300 fun _ _ => by simp only [Module.End.mul_apply, matrix_linear_eq_lem_4584, matrix_linear_eq_lem_1124]
section
variable (u : IsUnit (matrix_linear_mem_lem_2370 L R).det)
include u
theorem rep (φ : IsPolynomialRingsEqPred490 n R →ₗ[R] R) : ∃ y, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ y = φ x := ⟨(matrix_linear_mem_lem_2370 L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem tot_deg_ne_zero_lem_2 {δ : CoreArithmeticNs1920 n R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) : ∃ y, δ = ad L R y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ matrixDef_478 L R)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)⟩
  have : _ = (ad L R (ad L R b *ᵥ a) * δ).trace := e (ad L R b *ᵥ a)
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, d, matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm
end
def PolynomialRingsNs2058 (ρ : ℕ) (M : CoreArithmeticNs1920 n R) : Prop :=
  ∀ (P : Matrix (Fin (ρ + 1)) (Fin n) R) (Q : Matrix (Fin n) (Fin (ρ + 1)) R), (P * M * Q).det = 0
theorem PolynomialRingsNs2058.mul {M : CoreArithmeticNs1920 n R} (h : PolynomialRingsNs2058 ρ M) (U V : CoreArithmeticNs1920 n R) : PolynomialRingsNs2058 ρ (U * M * V) := fun P Q => by
  simpa only [Matrix.mul_assoc] using h (P * U) (V * Q)
theorem matrix_det_eq_lem_168 (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R) : PolynomialRingsNs2058 ρ (B * C) := fun P Q => by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc]
  generalize P * B = A, C * Q = A'
  rw [show A * A' = (of fun i => (Fin.cons 0 (A i) : Fin (ρ + 1) → R)) * of (Fin.cons 0 A' : Fin (ρ + 1) → Fin (ρ + 1) → R) by
    ext i k; simp [mul_apply, Fin.sum_univ_succ]; rfl, det_mul, det_eq_zero_of_column_eq_zero 0 fun _ => rfl, zero_mul]
variable (L ρ) in
def MatrixLinearNs2330 (h : IsPolynomialRingsEqPred490 n R) : Prop := ∃ (S : CoreArithmeticNs1920 n R) (B : Matrix (Fin n) (Fin ρ) R) (C : Matrix (Fin ρ) (Fin n) R), ad L R h = B * C ∧
  ∀ i, ad L R ((1 - ad L R h * S)ᵀ i) * (1 - ad L R h * S) = 0 ∧ ad L R ((1 - ad L R h * S)ᵀ i) *ᵥ h = 0
variable {h : IsPolynomialRingsEqPred490 n R} {g g' : CoreArithmeticNs1920 n R}
theorem MatrixLinearNs2330.map (r : MatrixLinearNs2330 ρ L h) {R' : Type} [CommRing R'] (φ : R →+* R') : MatrixLinearNs2330 ρ L (φ ∘ h) := by
  obtain ⟨S, B, C, e, c⟩ := r
  refine ⟨φ.mapMatrix S, B.map φ, C.map φ, by rw [← matrix_sum_eq_lem_132, e, RingHom.mapMatrix_apply, Matrix.map_mul], fun i => ?_⟩
  rw [← matrix_sum_eq_lem_132 φ h, ← map_mul, ← map_one φ.mapMatrix, ← map_sub,
    show (φ.mapMatrix (1 - ad L R h * S))ᵀ i = φ ∘ (1 - ad L R h * S)ᵀ i from rfl, ← matrix_sum_eq_lem_132, ← map_mul, MatrixLinearNs2106.matrix_eq_lem_24, (c i).1, (c i).2]
  exact ⟨map_zero _, funext fun _ => map_zero φ⟩
theorem det_sum_exists_lem {ε : R} (e : ε * ε = 0) {M N : CoreArithmeticNs1920 (ρ + 1) R} (a : ∀ i, M i 0 = 0) (b : ∀ i j, M i (Fin.succ j) = (1 : CoreArithmeticNs1920 _ R) i j.succ)
    (c : ∀ i, N i 0 = (1 : CoreArithmeticNs1920 _ R) i 0) (z : (M + ε • N).det = 0) : ε = 0 := by
  rw [show M + ε • N = (1 + ε • N) * diagonal (Fin.cons ε fun _ => 1) from Matrix.ext fun i j => by
    rw [mul_diagonal, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine j.cases ?_ fun j => by rw [b, Fin.cons_succ, mul_one]
    rw [a, c, Fin.cons_zero]
    linear_combination -(1 : CoreArithmeticNs1920 _ R) i 0 * e, det_mul, ((isUnit_iff_isUnit_det _).1 (IsNilpotent.isUnit_one_add
      ⟨2, by rw [_root_.smul_pow, sq ε, e, zero_smul]⟩)).mul_right_eq_zero] at z
  simpa [Fin.prod_univ_succ] using z
variable (L) in
def MatrixLinearNs76 (g : CoreArithmeticNs1920 n R) : Prop := ∃ Y : CoreArithmeticNs1920 n R[X], MatrixLinearNs2814 L (1 + (X : R[X]) • Y) ∧ (evalRingHom 1).mapMatrix (1 + (X : R[X]) • Y) = g
theorem MatrixLinearNs76.mul : MatrixLinearNs76 L g → MatrixLinearNs76 L g' → MatrixLinearNs76 L (g * g') := fun ⟨Y, a, b⟩ ⟨Y', a', b'⟩ => ⟨Y + (1 + (X : R[X]) • Y) * Y', by
  rw [smul_add, ← add_assoc, ← mul_smul_comm, ← mul_one_add, map_mul, b, b']
  exact ⟨a.mul a', rfl⟩⟩
variable [Algebra ℚ R]
theorem matrix_linear_eq_lem_13692 {y : IsPolynomialRingsEqPred490 n R} (z : IsNilpotent (ad L R y)) : MatrixLinearNs76 L (exp (ad L R y)) := by
  have z' : IsNilpotent (ad L R[X] ((X : R[X]) • C ∘ y)) := by rw [matrix_linear_eq_zero_lem_1314, ← matrix_sum_eq_lem_132]; exact (z.map _).smul _
  obtain ⟨c, e, -⟩ := sum_eq_lem_1124 z'
  refine ⟨ad L R[X] (C ∘ y) * (1 + ad L R[X] ((X : R[X]) • C ∘ y) * c), ?_⟩
  rw [← smul_mul_assoc, ← matrix_linear_eq_zero_lem_1314, mul_one_add, ← add_assoc, ← mul_assoc, ← e, z'.map_exp, matrix_sum_eq_lem_132]
  exact ⟨matrix_linear_eq_lem_5150 z', congrArg (fun v => exp (ad L R v)) (funext fun i => by simp)⟩
theorem convexMeasureDef_2 (M : CoreArithmeticNs1920 n R[X]) (k : ∀ (R' : Type) [CommRing R'] [Algebra ℚ R'] (π : R[X] →+* R'), IsNilpotent (π X) →
    PolynomialRingsNs2058 ρ (π.mapMatrix M)) : PolynomialRingsNs2058 ρ ((evalRingHom 1).mapMatrix M) := fun P Q => by
  have z : (P.map C * M * Q.map C).det = 0 := Polynomial.ext fun N => X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      exact k _ _ ⟨N + 1, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩ _ _)))
    N N.lt_succ_self
  have := congrArg (evalRingHom 1) z
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, map_zero,
    show evalRingHom (1 : R) ∘ C = id from funext fun _ => eval_C, Matrix.map_id, Matrix.map_id] at this
theorem matrix_linear_eq_lem_13978 (r : MatrixLinearNs2330 ρ L h) (x : IsPolynomialRingsEqPred490 n R) : PolynomialRingsNs2058 ρ (ad L R x) := by
  have := convexMeasureDef_2 (ρ := ρ) (ad L R[X] (C ∘ h + (X : R[X]) • C ∘ (x - h))) fun R' _ _ π ⟨j, z⟩ => by
    obtain ⟨S, B, B', e, c⟩ := r.map (π.comp C)
    choose m hm using fun i => lift (c i).1 (c i).2 j 0 (by rwa [zero_add]) 0 (π.comp C ∘ (x - h)) (mulVec_zero _)
    rw [matrix_sum_eq_lem_132, show π ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h) from
      funext fun i => by simp]
    generalize ad L R' (π.comp C ∘ h + π X • 0 + π X ^ (0 + 1) • π.comp C ∘ (x - h)) = A at hm
    have k : A * (1 - ad L R' (π.comp C ∘ h) * S + π X • (of m)ᵀ) = 0 := Matrix.ext fun a i => congrFun (hm i) a
    obtain ⟨V, hV⟩ := (IsNilpotent.isUnit_one_add (r := π X • (of m)ᵀ) ⟨j, by rw [_root_.smul_pow, z, zero_smul]⟩).exists_right_inv
    rw [sub_add_eq_add_sub, mul_sub, sub_eq_zero, e] at k
    have := (matrix_det_eq_lem_168 B B').mul A (S * V)
    rwa [← mul_assoc, mul_assoc A, ← k, mul_assoc, hV, mul_one] at this
  rwa [matrix_sum_eq_lem_132, show evalRingHom 1 ∘ (C ∘ h + (X : R[X]) • C ∘ (x - h)) = x from funext fun i => by simp] at this
variable (u : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) (r : MatrixLinearNs2330 ρ L h)
include u r
theorem matrix_linear_eq_lem_9734 (a : MatrixLinearNs2814 L (1 + g)) (z : IsNilpotent g) : PolynomialRingsNs2058 ρ g := by
  obtain ⟨k, z⟩ := z
  obtain ⟨N, n1, polynomial_rings_not_lem_24, -⟩ := abs_exists_lem_232 k g (by rw [pow_succ, z, zero_mul])
  have q := matrix_linear_eq_lem_4852 ((matrix_linear_eq_lem_11604 N N).add_right (matrix_linear_eq_lem_10508 N N)) (combinatoricsGraphDef_230.witt_subspace_exists_lem_2 n1) ((det_exists_lem_38 N N).isNilpotent_add (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 n1) (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 n1))
    (β := matrixDef_478 L R) (by
      rw [IsNilpotent.exp_add_of_commute (det_exists_lem_38 N N) (matrix_linear_eq_lem_5414.witt_subspace_exists_lem_2 n1) (matrix_linear_eq_lem_12936.witt_subspace_exists_lem_2 n1), ← combinatoricsGraphDef_230.ex n1, ← matrix_linear_eq_lem_5414.ex n1, ← matrix_linear_eq_lem_12936.ex n1, polynomial_rings_not_lem_24]
      exact LinearMap.ext fun x => by rw [Module.End.mul_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584]; exact a x)
  obtain ⟨y, rfl⟩ := tot_deg_ne_zero_lem_2 (L := L) (δ := N) (by
    rw [show matrix_linear_mem_lem_2370 L R = (algebraMap ℚ R).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm,
      ← RingHom.map_det]
    exact u.isUnit.map _) fun x => eq_sub_of_add_eq (by
      have := (LinearMap.congr_fun q x).symm
      rwa [LinearMap.add_apply, LinearMap.add_apply, matrix_linear_eq_lem_11476, matrix_linear_eq_lem_1124, matrix_linear_eq_lem_4584] at this)
  obtain ⟨c, e, -⟩ := sum_eq_lem_1124 n1
  rw [polynomial_rings_not_lem_24, add_assoc, add_right_inj, mul_assoc, ← mul_one_add] at e
  rw [e, ← one_mul (ad L R y * _), ← mul_assoc]
  exact (matrix_linear_eq_lem_13978 r y).mul _ _
theorem matrix_linear_eq_lem_4780 (p : MatrixLinearNs76 L g) : PolynomialRingsNs2058 ρ (g - 1) := by
  obtain ⟨Y, a, rfl⟩ := p
  rw [map_add, map_one, add_sub_cancel_left]
  refine convexMeasureDef_2 _ fun R' _ _ π ⟨j, z⟩ => matrix_linear_eq_lem_9734 u (r.map (π.comp C)) (by simpa only [map_add, map_one] using artin_galois_eq_lem_9362 π a) ⟨j, ?_⟩
  rw [show π.mapMatrix ((X : R[X]) • Y) = π X • π.mapMatrix Y from Matrix.ext fun _ _ => map_mul π _ _, _root_.smul_pow, z, zero_smul]
omit u r
variable {F : Type} [Field F]
theorem coprime_exists_of_separable_lem {M : CoreArithmeticNs1920 n F} (s : (minpoly F M).Separable) : ∃ S, M * (1 - M * S) = 0 := by
  obtain ⟨q, ⟨a, b, e⟩, z⟩ : ∃ q : F[X], IsCoprime X q ∧ aeval M (X * q) = 0 := by
    by_cases d : X ∣ minpoly F M
    · obtain ⟨q, e⟩ := d
      exact ⟨q, (e ▸ s).isCoprime, e ▸ minpoly.aeval F M⟩
    · exact ⟨_, irreducible_X.coprime_iff_not_dvd.2 d, by rw [map_mul, minpoly.aeval, mul_zero]⟩
  have := congrArg (aeval M) (show X * (1 - X * a) = b * (X * q) by linear_combination -X * e)
  rw [map_mul _ b, z, mul_zero, map_mul, map_sub, map_one, map_mul, aeval_X] at this
  exact ⟨_, this⟩
theorem computable_abs_exists_lem (M : CoreArithmeticNs1920 n F) : ∃ (B : Matrix (Fin n) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin n) F), M = B * C := by
  let β := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
  refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ β.symm.toLinearMap),
    LinearMap.toMatrix' (β.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  refine (LinearMap.toMatrix'_toLin' M).symm.trans (.trans (congrArg _ (LinearMap.ext fun x => ?_)) (LinearMap.toMatrix'_comp _ _))
  exact (congrArg Subtype.val (β.symm_apply_apply (M.mulVecLin.rangeRestrict x))).symm
open LinearMap Module in
theorem matrixDef_10 {M H A : CoreArithmeticNs1920 n F} (a : H * A = 0) (i : ∀ v, M ^ n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) {c : IsPolynomialRingsEqPred490 n F} (c0 : c ≠ 0)
    (k : M *ᵥ c = 0) : ∃ (P : Matrix (Fin (H.rank + 1)) (Fin n) F) (q : Fin H.rank → IsPolynomialRingsEqPred490 n F), P *ᵥ c = Pi.single 0 1 ∧
      ∀ j, P *ᵥ M *ᵥ q j = Pi.single j.succ 1 := by
  have abs_ne_zero_lem_140 : ∀ j v, M ^ (n + j) *ᵥ v = 0 → M ^ n *ᵥ v = 0 := fun j v z => by
    have := End.ker_pow_eq_ker_pow_finrank_of_le (f := toLin' M) (m := n + j) (by simp)
    rw [finrank_fin_fun, ← toLin'_pow, ← toLin'_pow] at this
    exact this.le z
  have d1 := finrank_le_finrank_of_injective (f := (A.mulVecLin.domRestrict (ker (M ^ (n + 1)).mulVecLin)).codRestrict
    (ker H.mulVecLin) fun v => (mulVec_mulVec v.1 H A).trans (by rw [a, zero_mulVec])) ((injective_iff_map_eq_zero _).2
      fun v z => Subtype.ext (i v (abs_ne_zero_lem_140 1 v v.2) (congrArg Subtype.val z)))
  have d2 := finrank_range_add_finrank_ker H.mulVecLin
  have d3 := finrank_range_add_finrank_ker (M ^ (n + 1)).mulVecLin
  obtain ⟨p, hp⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := range (M ^ (n + 1)).mulVecLin) (n := H.rank)
    (by rw [Matrix.rank]; omega)
  choose w hw using fun j => (p j).2
  have li := (hp.map' _ (Submodule.ker_subtype _)).finCons (x := c) fun m => by
    obtain ⟨v, e⟩ := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (p j).2) m
    rw [mulVecLin_apply] at e
    exact c0 (by rw [← e, pow_succ', ← mulVec_mulVec, abs_ne_zero_lem_140 2 v (by rw [pow_succ', ← mulVec_mulVec, e, k]), mulVec_zero])
  obtain ⟨l, hl⟩ := (Fintype.linearCombination F _).exists_leftInverse_of_injective
    (ker_eq_bot.2 li.fintypeLinearCombination_injective)
  have t := fun j => LinearMap.congr_fun hl (Pi.single j 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, id_apply] at t
  exact ⟨toMatrix' l, fun j => M ^ n *ᵥ w j, (toMatrix'_mulVec _ _).trans (t 0), fun j => (toMatrix'_mulVec _ _).trans
    (.trans (congrArg l (by rw [mulVec_mulVec, ← pow_succ']; exact hw j)) (t j.succ))⟩

theorem finrank_le_of_nat_deg_lem_4 : IsMatrixLinearEqZeroPred48 := fun D F _ _ g A h i s matrixLinearDef_184 hA inj a b ga gb => by_contra fun c0 => by
  obtain ⟨R, _, _, ψ, ε, e0, e⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (_ : AlgebraicClosure F →+* R) (ε : R),
      ε ≠ 0 ∧ ε * ε = 0 := ⟨DualNumber (AlgebraicClosure F), _, inferInstance, algebraMap _ _, DualNumber.eps,
    fun z => one_ne_zero (congrArg TrivSqZeroExt.snd z), DualNumber.eps_mul_eps⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp (algebraMap F _) := ⟨_, rfl⟩
  have p : ∀ x ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad D.L (AlgebraicClosure F) x) ∧ u = exp (ad D.L (AlgebraicClosure F) x)},
      MatrixLinearNs2814 D.L x ∧ MatrixLinearNs76 D.L (ψ.mapMatrix x) := fun x m => by
    induction m using Submonoid.closure_induction with
    | mem _ m =>
      obtain ⟨y, z, rfl⟩ := m
      exact ⟨matrix_linear_eq_lem_5150 z, by rw [z.map_exp, matrix_sum_eq_lem_132]; exact matrix_linear_eq_lem_13692 (matrix_sum_eq_lem_132 ψ y ▸ z.map _)⟩
    | one => exact ⟨fun _ => by simp, 0, fun _ => by simp, by simp⟩
    | mul _ _ _ _ p q => exact ⟨p.1.mul q.1, by rw [map_mul]; exact p.2.mul q.2⟩
  obtain ⟨p1, p2⟩ := p _ i
  have gc : g *ᵥ ad D.L F a *ᵥ b = ad D.L F a *ᵥ b := (algebraMap F (AlgebraicClosure F)).injective.comp_left (by
    have := p1.matrix_linear_le_of_matrix_lem_2 (algebraMap F _ ∘ a) (algebraMap F _ ∘ b)
    simpa only [← RingHom.mapMatrix_apply, ← matrix_sum_eq_lem_132, MatrixLinearNs2106.matrix_eq_lem_24, ga, gb] using this)
  obtain ⟨S, hS⟩ := coprime_exists_of_separable_lem s
  obtain ⟨B, B', f⟩ := computable_abs_exists_lem (ad D.L F h)
  have IsNormNormLePred : ∀ j, ad D.L F h *ᵥ (1 - ad D.L F h * S)ᵀ j = 0 := fun j => funext fun x => congrFun (congrFun hS x) j
  have r : MatrixLinearNs2330 _ D.L h := ⟨S, B, B', f, fun j => ⟨Matrix.ext fun x k => congrFun (matrixLinearDef_184 _ _ (IsNormNormLePred j) (IsNormNormLePred k)) x,
    by rw [matrix_eq_lem_1910, IsNormNormLePred, neg_zero]⟩⟩
  obtain ⟨P, q, q0, witt_subspace_eq_lem_336⟩ := matrixDef_10 hA inj c0 (by rw [sub_mulVec, gc, one_mulVec, sub_self])
  have z : ad D.L R (ε • φ ∘ a) ^ 2 = 0 := by rw [matrix_linear_eq_zero_lem_1314, _root_.smul_pow, sq ε, e, zero_smul]
  obtain ⟨c, x, -⟩ := sum_eq_lem_1124 ⟨2, z⟩
  have k := matrix_linear_eq_lem_4780 (det_ne_zero_lem_14 D.mem) (r.map φ) (p2.mul (matrix_linear_eq_lem_13692 ⟨2, z⟩)) (P.map φ) ((of (Fin.cons b q))ᵀ.map φ)
  rw [x, ← sq, z, zero_mul, add_zero, show ψ.mapMatrix (g.map _) = φ.mapMatrix g from hφ ▸ rfl, mul_one_add, add_sub_right_comm,
    matrix_linear_eq_zero_lem_1314, mul_smul_comm, ← matrix_sum_eq_lem_132, ← map_mul, ← map_one φ.mapMatrix, ← map_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at k
  have t : ∀ (M : CoreArithmeticNs1920 D.n F) x j, (P * M * (of (Fin.cons b q))ᵀ).map φ x j = φ ((P *ᵥ M *ᵥ (Fin.cons b q : _ → IsPolynomialRingsEqPred490 D.n F) j) x) :=
    fun M x j => by rw [mulVec_mulVec]; rfl
  refine e0 (det_sum_exists_lem e (fun x => ?_) (fun x j => ?_) (fun x => ?_) k)
  · rw [t, Fin.cons_zero, sub_mulVec, gb, one_mulVec, sub_self, mulVec_zero, Pi.zero_apply, map_zero]
  · rw [t, Fin.cons_succ, witt_subspace_eq_lem_336, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]
  · rw [t, Fin.cons_zero, ← mulVec_mulVec b, gc, q0, Pi.single_apply, one_apply, apply_ite φ, map_one, map_zero]

end PureShimura.CoreArithmeticNs1734.MatrixLinearNs886
