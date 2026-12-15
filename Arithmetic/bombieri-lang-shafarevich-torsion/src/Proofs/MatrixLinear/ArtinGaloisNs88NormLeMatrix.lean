import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.ArtinGaloisNs88
open Matrix Module Polynomial
open Fintype (card)
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_le_of_matrix_abs_lem_2 {x : Matrix ι ι ℤ} {K : ℕ} (h : ∀ i j, |x i j| ≤ K) {μ : ℂ} (r : (IsAbsPropPred2 ℂ x).charpoly.IsRoot μ) : ‖μ‖ ≤ card ι * K := by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans r)
  rw [sub_mulVec, sub_eq_zero] at e
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, show μ • v = IsAbsPropPred2 ℂ x *ᵥ v from e ▸ _root_.funext fun i => by simp [mulVec_diagonal]]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * ‖v‖) fun j _ => ?_).trans (by simp [mul_assoc]))
  rw [norm_mul]
  exact mul_le_mul (by simpa using (Int.cast_le (R := ℝ)).2 (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem nat_deg_exists_lem_2 {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {a b : Matrix ι ι ℤ} {m : ℕ} (m0 : 0 < m) (e : Q * IsAbsPropPred2 ℝ b = m • ((IsAbsPropPred2 ℝ a)ᵀ * Q)) :
    (∀ μ, (IsAbsPropPred2 ℂ (b * a)).charpoly.IsRoot μ → 0 ≤ μ) ∧ (IsNilpotent (b * a) → a = 0) := by
  obtain ⟨C, u, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨D, h1⟩ := u.exists_left_inv
  have h2 : Dᴴ * Cᴴ = 1 := by rw [← conjTranspose_mul, mul_eq_one_comm.1 h1, conjTranspose_one]
  rw [star_eq_conjTranspose, ← conjTranspose_eq_transpose_of_trivial, ← Nat.cast_smul_eq_nsmul ℝ] at e
  have s : C * IsAbsPropPred2 ℝ (b * a) * D = (m : ℝ) • ((C * IsAbsPropPred2 ℝ a * D)ᴴ * (C * IsAbsPropPred2 ℝ a * D)) :=
    calc _ = Dᴴ * (Cᴴ * C * IsAbsPropPred2 ℝ b) * IsAbsPropPred2 ℝ a * D := by simp only [matrix_eq_lem_372, ← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = _ := by simp only [e, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have matrix_linear_eq_lem_1060 := (posSemidef_conjTranspose_mul_self (C * IsAbsPropPred2 ℝ a * D)).smul (Nat.cast_nonneg (α := ℝ) m)
  refine ⟨fun μ r => ?_, fun n => ?_⟩
  · rw [show IsAbsPropPred2 ℂ (b * a) = (D * (C * IsAbsPropPred2 ℝ (b * a))).map Complex.ofRealHom by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]; ext; simp, charpoly_map, charpoly_mul_comm, s,
      matrix_linear_eq_lem_1060.1.charpoly_eq, IsRoot, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at r
    obtain ⟨i, -, r⟩ := r
    rw [show μ = matrix_linear_eq_lem_1060.1.eigenvalues i by simpa [sub_eq_zero] using r]
    exact Complex.zero_le_real.2 (matrix_linear_eq_lem_1060.eigenvalues_nonneg i)
  · have t := congrArg trace s
    rw [trace_mul_cycle, h1, Matrix.one_mul, show trace (IsAbsPropPred2 ℝ (b * a)) = 0 from (isNilpotent_trace_of_isNilpotent (n.map (Int.castRingHom ℝ).mapMatrix)).eq_zero,
      trace_smul, eq_comm, smul_eq_zero_iff_right (by exact_mod_cast m0.ne'), trace_conjTranspose_mul_self_eq_zero_iff] at t
    have := congrArg (D * · * C) t
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at this
    rw [Matrix.mul_assoc, h1, Matrix.mul_one] at this
    ext i j
    simpa using congrFun (congrFun this i) j
variable {A : Type} [Ring A] {r : ℕ} (b : Basis (Fin r) ℤ A) {s : A →+* Matrix ι ι ℤ} (inj : Function.Injective s)
def matrixDef_8 : A →+* Matrix (Fin r) (Fin r) ℂ := (Int.castRingHom ℂ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
variable (A) in
def matrixLinearDef_1116 : A →ₗ[ℤ] A →ₗ[ℤ] ℤ := (LinearMap.mul ℤ A).compr₂ (LinearMap.trace ℤ A ∘ₗ LinearMap.mul ℤ A)
theorem det_eq_lem_238 (x y : A) : matrixLinearDef_1116 A x y = LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) :=
  congrArg (LinearMap.trace ℤ A) (LinearMap.ext fun _ => rfl : LinearMap.mul ℤ A (x * y) = LinearMap.mulLeft ℤ (x * y))
theorem det_eq_lem_72 : matrix_linear_eq_lem_10600 b = (of fun i j => matrixLinearDef_1116 A (b i) (b j)).det := by simp only [det_eq_lem_238, matrix_linear_eq_lem_10600]
theorem matrix_mem_lem_138 (x y : A) : (matrixLinearDef_1116 A x y : ℂ) = (matrixDef_8 b (x * y)).charpoly.roots.sum := by
  rw [← trace_eq_sum_roots_charpoly, det_eq_lem_238, LinearMap.trace_eq_matrix_trace ℤ b, Algebra.toMatrix_lmul_eq]
  exact AddMonoidHom.map_trace (Int.castRingHom ℂ) _
include inj
theorem matrix_linear_exists_of_poly_lem (x : A) {μ : ℂ} (h : μ ∈ (matrixDef_8 b x).charpoly.roots) : (IsAbsPropPred2 ℂ (s x)).charpoly.IsRoot μ := by
  have z : (s x).charpoly.eval₂ (Int.castRingHom A) x = 0 := inj ((hom_eval₂ _ _ s x).trans
    ((congrArg ((s x).charpoly.eval₂ · (s x)) (RingHom.ext_int _ _)).trans ((s x).aeval_self_charpoly.trans s.map_zero.symm)))
  have e : aeval (matrixDef_8 b x) (IsAbsPropPred2 ℂ (s x)).charpoly = 0 := by
    rw [show IsAbsPropPred2 ℂ (s x) = (s x).map (Int.castRingHom ℂ) from rfl, charpoly_map, aeval_def, eval₂_map, RingHom.ext_int (RingHom.comp _ _) ((matrixDef_8 b).comp (Int.castRingHom A)),
      ← hom_eval₂, z, map_zero]
  have := spectrum.subset_polynomial_aeval (matrixDef_8 b x) (IsAbsPropPred2 ℂ (s x)).charpoly ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots h), rfl⟩
  exact by_contra fun n => spectrum.mem_iff.1 this (by rw [e, sub_zero]; exact (Ne.isUnit n).map _)
theorem matrix_linear_ne_zero_of_matrix_lem_2 {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (ad : ∀ a, ∃ (m : ℕ) (c : A), 0 < m ∧ Q * IsAbsPropPred2 ℝ (s c) = m • ((IsAbsPropPred2 ℝ (s a))ᵀ * Q)) : matrix_linear_eq_lem_10600 b ≠ 0 := fun z => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((det_eq_lem_72 b).symm.trans z)
  obtain ⟨a, rfl⟩ := b.equivFun.surjective v
  have f : (matrixLinearDef_1116 A).flip a = 0 := b.ext fun i => by
    rw [← b.sum_equivFun a, LinearMap.flip_apply, map_sum]
    exact (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)).trans (congrFun e i)
  obtain ⟨m, c, m0, h⟩ := ad a
  obtain ⟨p1, p2⟩ := nat_deg_exists_lem_2 hQ m0 h
  rw [← map_mul] at p1 p2
  have z := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (fun μ h => p1 μ (matrix_linear_exists_of_poly_lem b inj (c * a) h))
    ((matrix_mem_lem_138 b _ _).symm.trans (Int.cast_eq_zero.2 (LinearMap.congr_fun f c)))
  have n := (matrixDef_8 b (c * a)).aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), Multiset.map_congr rfl fun μ h => (by rw [z μ h, map_zero, sub_zero] : X - C μ = X),
    Multiset.map_const', Multiset.prod_replicate, map_pow, aeval_X, ← map_pow, ← map_zero (matrixDef_8 b)] at n
  have := p2 (IsNilpotent.map ⟨_, Algebra.leftMulMatrix_injective b (Matrix.map_injective (Int.cast_injective (α := ℂ)) n)⟩ s)
  exact v0 (by rw [inj (this.trans s.map_zero.symm), map_zero])
theorem le {X : ℕ} (sp : Submodule.span ℤ (Set.range (Subtype.val : {a : A // ∀ i j, |s a i j| ≤ X} → A)) = ⊤) :
    |matrix_linear_eq_lem_10600 b| ≤ (r.factorial * (r * (card ι * (card ι * (X * X)))) ^ r : ℕ) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall.1 fun h => one_ne_zero (b.det_self.symm.trans (DFunLike.congr_fun
    (MultilinearMap.ext_of_span_eq_top (g := fun _ => Subtype.val) (fun _ => sp) (φ := b.det.toMultilinearMap) (φ' := 0) h) ⇑b))
  have g : (of fun i j => matrixLinearDef_1116 A (v i) (v j)) = (b.toMatrix fun i => v i)ᵀ * (of fun i j => matrixLinearDef_1116 A (b i) (b j)) * b.toMatrix fun i => v i := by
    ext i j
    rw [of_apply, ← b.sum_repr (v i), ← b.sum_repr (v j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_apply, transpose_apply, of_apply, Finset.sum_mul, Finset.mul_sum,
      Basis.toMatrix_apply]
    first
    | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  replace core_arithmetic_eq_lem_15176 : (b.toMatrix fun i => (v i : A)).det ≠ 0 := core_arithmetic_eq_lem_15176
  have d : |(of fun i j => matrixLinearDef_1116 A (v i) (v j)).det| ≤ (card (Fin r)).factorial • ((r * (card ι * (card ι * (X * X))) : ℕ) : ℤ) ^ card (Fin r) :=
      det_le (abv := AbsoluteValue.abs) fun i j => by
    show |matrixLinearDef_1116 A (v i) (v j)| ≤ _
    have := (norm_multiset_sum_le (matrixDef_8 b (v i * v j)).charpoly.roots).trans (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun μ h => norm_le_of_matrix_abs_lem_2 (K := card ι * (X * X)) (fun k l => by
      rw [map_mul, mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * X : ℤ) fun t _ => (abs_mul _ _).trans_le
        (mul_le_mul ((v i).2 k t) ((v j).2 t l) (abs_nonneg _) (by positivity))).trans (by simp))) (matrix_linear_exists_of_poly_lem b inj (v i * v j) h)))
    rw [← matrix_mem_lem_138, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  rw [g, det_mul, det_mul, det_transpose, Fintype.card_fin, nsmul_eq_mul, mul_right_comm, abs_mul, ← det_eq_lem_72] at d
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (mul_ne_zero core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176))).trans (d.trans_eq (by push_cast; rfl))
omit inj
theorem submodule_abs_le_of_matrix_lem {O : Subring (Matrix ι ι ℤ)} {X : ℕ} (matrix_linear_le_lem_2338 : ConvexMeasurePermNs X (O : Set (Matrix ι ι ℤ))) :
    Submodule.span ℤ (Set.range (Subtype.val : {a : O // ∀ i j, |O.subtype a i j| ≤ X} → O)) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨y, m, e⟩ := (AddSubgroup.closure_le ((Submodule.span ℤ (Set.range (Subtype.val : {a : O // ∀ i j, |O.subtype a i j| ≤ X} → O))).toAddSubgroup.map
    O.subtype.toAddMonoidHom)).2 (fun a h => ⟨⟨a, h.1⟩, Submodule.subset_span ⟨⟨_, h.2⟩, rfl⟩, rfl⟩) (matrix_linear_le_lem_2338 x.2)
  exact (Subtype.ext e : y = x) ▸ m
theorem abelian_heights_le_lem_14 {R X n r : ℕ} (matrix_linear_mem_of_mvpoly_poly_lem_134 : CoreArithmeticNs1418.ContainsSpecialLinear R) (matrixDef_284 : n ≤ R) (rk : r ≤ R * R) : X ≤ tensorPower 2 R X ∧ r.factorial * (r * (n * (n * (X * X)))) ^ r ≤ tensorPower 2 R X := by
  have ArtinGaloisNs1956 : 1 ≤ R := le_trans (by norm_num) matrix_linear_mem_of_mvpoly_poly_lem_134
  have a : ∀ j, CoreArithmeticNs1418.Le j R R := fun _ => .coreArithmeticDef_56 le_rfl
  have coreArithmeticDef_222 : R * 8 * (R * R) ≤ CoreArithmeticNs1418.E 2 R := CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 ((((a 0).mul .abelian_heights_le_lem_14).mul ((a 0).mul (a 0))).mono))
  have up : ∀ n ≤ R * 8 * (R * R), (X + 2) ^ n ≤ tensorPower 2 R X := fun n h => Nat.pow_le_pow_right (by omega) (h.trans coreArithmeticDef_222)
  have coreArithmeticDef_942 : X ≤ (X + 2) ^ R := (Nat.le_add_right X 2).trans (Nat.le_self_pow (by omega) _)
  have matrix_linear_eq_lem_2478 : R ≤ (X + 2) ^ R := (Nat.lt_pow_self (by omega)).le
  refine ⟨coreArithmeticDef_942.trans (up R (by nlinarith [Nat.mul_le_mul ArtinGaloisNs1956 ArtinGaloisNs1956])), le_trans ?_ (up _ le_rfl)⟩
  rw [pow_mul (X + 2) (R * 8), pow_mul (X + 2) R]
  generalize (X + 2) ^ R = Y at coreArithmeticDef_942 matrix_linear_eq_lem_2478
  have r2 := rk.trans (Nat.mul_le_mul matrix_linear_eq_lem_2478 matrix_linear_eq_lem_2478)
  have c1 := matrixDef_284.trans matrix_linear_eq_lem_2478
  have : r * (r * (n * (n * (X * X)))) ≤ Y * Y * (Y * Y * (Y * (Y * (Y * Y)))) := by gcongr
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (this.trans_eq (by ring : _ = Y ^ 8)) _).trans (Nat.pow_le_pow_right (pow_pos (ArtinGaloisNs1956.trans matrix_linear_eq_lem_2478) _) rk)
theorem inj_exists_of_matrix_lem {A : Type} [Ring A] {s : A →+* Matrix ι ι ℤ} (inj : Function.Injective s) : ∃ r ≤ card ι * card ι, Nonempty (Basis (Fin r) ℤ A) := by
  replace inj : Function.Injective s.toAddMonoidHom.toIntLinearMap := inj
  have := Module.Finite.of_injective _ inj
  have : Module.IsTorsionFree ℤ A := inj.moduleIsTorsionFree _ (map_smul _)
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  exact ⟨_, (LinearMap.finrank_le_finrank_of_injective inj).trans (by simp [finrank_matrix]), ⟨finBasis ℤ A⟩⟩
end TorsionPoints.P.ArtinGaloisNs88
theorem TorsionPoints.P.matrix_linear_eq_lem_10600 : TorsionPoints.IsMatrixLinearEqPred1560 := by
  intro ι _ _ R X Q O matrix_linear_mem_of_mvpoly_poly_lem_134 matrixDef_284 hQ ad matrix_linear_le_lem_2338
  obtain ⟨r, rk, ⟨b⟩⟩ := ArtinGaloisNs88.inj_exists_of_matrix_lem O.subtype_injective
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := ArtinGaloisNs88.abelian_heights_le_lem_14 (X := X) matrix_linear_mem_of_mvpoly_poly_lem_134 matrixDef_284 (rk.trans (Nat.mul_le_mul matrixDef_284 matrixDef_284))
  exact ⟨matrix_linear_le_lem_2338.trans (AddSubgroup.closure_mono fun a h => ⟨h.1, fun i j => (h.2 i j).trans (Nat.cast_le.2 n1)⟩), r, b,
    ArtinGaloisNs88.matrix_linear_ne_zero_of_matrix_lem_2 b O.subtype_injective hQ fun a => (ad a a.2).imp fun _ ⟨c, m0, polynomial_rings_eq_of_matrix_lem_166, e⟩ => ⟨⟨c, polynomial_rings_eq_of_matrix_lem_166⟩, m0, e⟩,
    (ArtinGaloisNs88.le b O.subtype_injective (ArtinGaloisNs88.submodule_abs_le_of_matrix_lem matrix_linear_le_lem_2338)).trans (Nat.cast_le.2 polynomial_rings_not_lem_24)⟩
