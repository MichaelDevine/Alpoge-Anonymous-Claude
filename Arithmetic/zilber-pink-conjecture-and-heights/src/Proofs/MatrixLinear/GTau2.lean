import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Complex Filter Topology Metric

section
variable {R : Type} [CommRing R] {κ a b c : Type} [Fintype κ] [DecidableEq κ]
def tau_2 (G : κ → Matrix a b R) : Matrix (κ → a) (κ → b) R := of fun I J => ∏ l, G l (I l) (J l)
theorem witt_subspace_eq_of_matrix_lem_78 [Fintype b] (G : κ → Matrix a b R) (H : κ → Matrix b c R) : tau_2 G * tau_2 H = tau_2 fun l => G l * H l := by
  ext I J
  simp only [tau_2, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
variable (κ) in
def rho (g : Matrix a b R) : Matrix (κ → a) (κ → b) R := tau_2 fun _ => g
theorem matrix_eq_lem_1748 [Fintype b] (g : Matrix a b R) (h : Matrix b c R) : rho κ (g * h) = rho κ g * rho κ h := (witt_subspace_eq_of_matrix_lem_78 _ _).symm
theorem abelian_heights_eq_zero_lem_150 [DecidableEq a] : rho κ (1 : Matrix a a R) = 1 := by
  ext I J
  simp only [rho, tau_2, of_apply, one_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left,
    Finset.prod_const_one, funext_iff]
omit [DecidableEq κ] in
theorem mvpoly_poly_eq_lem_1212 {S : Type} [CommRing S] (f : R →+* S) (g : Matrix a b R) : (rho κ g).map f = rho κ (g.map f) := by
  ext I J
  simp only [rho, tau_2, map_apply, of_apply, map_prod]
variable [DecidableEq a]
theorem prod_mem_of_matrix_lem_12 (g x : Matrix a b R) (l : κ) (I J) : tau_2 (Function.update (fun _ => g) l x) I J =
    (∏ j ∈ Finset.univ.erase l, g (I j) (J j)) * x (I l) (J l) := by
  rw [tau_2, of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), Function.update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
variable (κ) in
def matrixDef_424 : Matrix a a R →ₗ[R] Matrix (κ → a) (κ → a) R where
  toFun x := ∑ l, tau_2 (Function.update (fun _ => 1) l x)
  map_add' x y := by ext I J; simp only [Matrix.sum_apply, Matrix.add_apply, prod_mem_of_matrix_lem_12, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    ext I J
    simp only [Matrix.sum_apply, Matrix.smul_apply, prod_mem_of_matrix_lem_12, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]
theorem matrix_sum_eq_lem_8 {S : Type} [CommRing S] (f : R →+* S) (x : Matrix a a R) : (matrixDef_424 κ x).map f = matrixDef_424 κ (x.map f) := by
  ext I J
  simp only [matrixDef_424, LinearMap.coe_mk, AddHom.coe_mk, map_apply, Matrix.sum_apply, prod_mem_of_matrix_lem_12, map_sum, map_mul, map_prod,
    one_apply, apply_ite f, map_one, map_zero]
variable [Fintype a]
theorem matrix_sum_lt_lem (x g : Matrix a a R) : matrixDef_424 κ x * rho κ g = ∑ l, tau_2 (Function.update (fun _ => g) l (x * g)) := by
  simp only [matrixDef_424, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_mul, rho, witt_subspace_eq_of_matrix_lem_78]
  refine Finset.sum_congr rfl fun l _ => congrArg tau_2 (funext fun j => ?_)
  by_cases h : j = l <;> simp [h]
theorem matrix_lt_lem_54 {x x' g : Matrix a a R} (h : g * x = x' * g) : rho κ g * matrixDef_424 κ x = matrixDef_424 κ x' * rho κ g := by
  rw [matrix_sum_lt_lem, ← h]
  simp only [matrixDef_424, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sum, rho, witt_subspace_eq_of_matrix_lem_78]
  refine Finset.sum_congr rfl fun l _ => congrArg tau_2 (funext fun j => ?_)
  by_cases h : j = l <;> simp [h]
def matrix_det_deriv_eq_zero_lem (A : Matrix κ b R) (I : κ → b) : R := (A.submatrix id I).det
omit [DecidableEq a] in
theorem det_eq_of_matrix_lem_184 (A : Matrix κ a R) (G : κ → Matrix a b R) (J : κ → b) :
    (matrix_det_deriv_eq_zero_lem A ᵥ* tau_2 G) J = (of fun k l => (A * G l) k (J l)).det := by
  simp only [vecMul, dotProduct, matrix_det_deriv_eq_zero_lem, det_apply', tau_2, of_apply, submatrix_apply, id, Finset.sum_mul, mul_apply, mul_assoc,
    ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
omit [DecidableEq a] in
theorem matrix_eq_lem_2600 (A : Matrix κ a R) (g : Matrix a b R) : matrix_det_deriv_eq_zero_lem A ᵥ* rho κ g = matrix_det_deriv_eq_zero_lem (A * g) := funext fun J => det_eq_of_matrix_lem_184 A _ J
theorem matrix_linear_eq_of_matrix_lem_80 {A : Matrix κ a R} {x : Matrix a a R} {C : Matrix κ κ R} (h : A * x = C * A) :
    matrix_det_deriv_eq_zero_lem A ᵥ* matrixDef_424 κ x = C.trace • matrix_det_deriv_eq_zero_lem A := by
  funext J
  have h1 : ∀ l, (matrix_det_deriv_eq_zero_lem A ᵥ* tau_2 (Function.update (fun _ => 1) l x)) J =
      (adjugate (A.submatrix id J) * (C * A.submatrix id J)) l l := fun l => by
    rw [det_eq_of_matrix_lem_184]
    refine Eq.trans ?_ (congrFun (cramer_eq_adjugate_mulVec (A.submatrix id J) fun k => (C * A) k (J l)) l)
    rw [cramer_apply]
    congr 1
    ext k j
    by_cases hj : j = l <;> simp [hj, updateCol_apply, h]
  simp only [matrixDef_424, LinearMap.coe_mk, AddHom.coe_mk, vecMul_sum, Finset.sum_apply, h1]
  change trace _ = _
  rw [trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, mul_comm]
  rfl
end

section
variable {κ a : Type} [Fintype κ] [DecidableEq κ] [Fintype a] [DecidableEq a]
open NormedSpace in
theorem has_deriv_eq_of_matrix_lem_4 (x : Matrix a a ℝ) (t : ℝ) (i j : a) :
    HasDerivAt (fun s : ℝ => exp (s • x) i j) ((x * exp (t • x)) i j) t := by
  open scoped Matrix.Norms.Operator in
  exact (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' x t)

theorem exp_eq_of_matrix_lem_12 {w : (κ → a) → ℝ} {x : Matrix a a ℝ} {c : ℝ} (h : w ᵥ* matrixDef_424 κ x = c • w) :
    w ᵥ* rho κ (NormedSpace.exp x) = Real.exp c • w := by
  funext J
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (w ᵥ* rho κ (NormedSpace.exp (s • x))) J)
      (c * (w ᵥ* rho κ (NormedSpace.exp (t • x))) J) t := fun t => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun I _ => (HasDerivAt.fun_finset_prod (u := Finset.univ)
      fun l _ => has_deriv_eq_of_matrix_lem_4 x t (I l) (J l)).const_mul (w I)
    refine this.congr_deriv ?_
    change _ = (c • (w ᵥ* rho κ (NormedSpace.exp (t • x)))) J
    rw [← smul_vecMul, ← h, vecMul_vecMul, matrix_sum_lt_lem]
    simp only [vecMul, dotProduct, Matrix.sum_apply, prod_mem_of_matrix_lem_12, smul_eq_mul]
  have h2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-c * s) * (w ᵥ* rho κ (NormedSpace.exp (s • x))) J) 0 t :=
    fun t => (((hasDerivAt_id t).const_mul (-c)).exp.fun_mul (h1 t)).congr_deriv (by simp only [id]; ring)
  have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) 1 0
  simp only [mul_one, one_smul, mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, abelian_heights_eq_zero_lem_150, vecMul_one,
    one_mul] at h3
  rw [Pi.smul_apply, ← h3, smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem has_deriv_eq_of_matrix_lem_6 (x : Matrix a a ℝ) (u v : a → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u ⬝ᵥ NormedSpace.exp (s • x) *ᵥ v) (u ⬝ᵥ NormedSpace.exp (t • x) *ᵥ x *ᵥ v) t := by
  rw [mulVec_mulVec, ← (((Commute.refl x).smul_right t).exp_right).eq]
  exact HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ => (has_deriv_eq_of_matrix_lem_4 x t i j).mul_const _).const_mul _

theorem sum_eq_lem_1124 {x : Matrix a a ℝ} {v : a → ℝ} (h : x *ᵥ x *ᵥ v = 0) : NormedSpace.exp x *ᵥ v = v + x *ᵥ v := by
  refine dotProduct_eq _ _ fun u => ?_
  have k : ∀ f : ℝ → ℝ, (∀ t, HasDerivAt f 0 t) → ∀ t, f t = f 0 := fun f hf t =>
    is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  have h1 := k _ fun t => (has_deriv_eq_of_matrix_lem_6 x u (x *ᵥ v) t).congr_deriv (by rw [h, mulVec_zero, dotProduct_zero])
  have h2 := k _ (fun t => ((has_deriv_eq_of_matrix_lem_6 x u v t).fun_sub ((hasDerivAt_id t).mul_const (u ⬝ᵥ x *ᵥ v))).congr_deriv
    (by rw [h1 t]; simp)) 1
  simp only [one_smul, id, one_mul, zero_smul, NormedSpace.exp_zero, one_mulVec, zero_mul, sub_zero] at h2
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, ← h2, sub_add_cancel]

theorem matrix_linear_exists_of_matrix_inj_lem_4 {ι : Type} (L : ι → Matrix a a ℤ) : ∃ (d : ℕ) (W : Matrix (Fin d) a ℤ), (∀ i, W * L i = 0) ∧
    Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
    ∀ w : a → ℂ, (∀ i, w ᵥ* (L i).map (Int.castRingHom ℂ) = 0) → ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨μ, f, -, hs, hi⟩ := exists_linearIndependent' ℂ
    fun (z : {z : a → ℤ // ∀ i, z ᵥ* L i = 0}) (k : a) => (z.1 k : ℂ)
  have := hi.finite
  let e := (Finite.equivFin μ).symm
  refine ⟨_, of fun k => (f (e k)).1, fun i => Matrix.ext fun k j => congrFun ((f (e k)).2 i) j,
    vecMul_injective_iff.2 (hi.comp e e.injective), fun w hw => ?_⟩
  suffices h : w ∈ LinearMap.range (Matrix.map (of fun k => (f (e k)).1) (Int.castRingHom ℂ)).vecMulLinear from
    h.imp fun _ => Eq.symm
  rw [range_vecMulLinear]
  change w ∈ Submodule.span ℂ (Set.range (((fun (z : {z : a → ℤ // ∀ i, z ᵥ* L i = 0}) (k : a) => (z.1 k : ℂ)) ∘ f) ∘ e))
  rw [e.surjective.range_comp, hs]
  let V := Submodule.span ℤ (Set.range w)
  have : Module.Finite ℤ V := Module.Finite.span_of_finite _ (Set.finite_range w)
  let β := Module.Free.chooseBasis ℤ V
  let w' : a → V := fun k => ⟨w k, Submodule.subset_span ⟨k, rfl⟩⟩
  have h1 : w = ∑ α, (β α : ℂ) • fun k => ((β.repr (w' k) α : ℤ) : ℂ) := funext fun k => by
    have := congrArg V.subtype (β.sum_repr (w' k))
    rw [map_sum] at this
    refine this.symm.trans ?_
    simp [mul_comm]
  rw [h1]
  refine sum_mem fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, fun i => funext fun j => ?_⟩, rfl⟩)
  have h2 : ∑ k, L i k j • w' k = 0 := Subtype.ext (by
    simpa [vecMul, dotProduct, mul_comm, w'] using congrFun (hw i) j)
  simpa [vecMul, dotProduct, mul_comm] using congrArg (fun v => β.repr v α) h2

theorem matrix_det_exists_lem_20 (E : Matrix a a ℂ) (h : E * E = E) : ∃ (N : ℕ) (A : Matrix (Fin N) a ℂ) (B : Matrix a (Fin N) ℂ),
    B * A = E ∧ A * B = 1 ∧ ∀ M, (E * M * E + (1 - E)).det = (A * M * B).det := by
  let β := Module.finBasis ℂ (LinearMap.range E.mulVecLin)
  let π := Pi.basisFun ℂ a
  have h1 : LinearMap.toMatrix β π (Submodule.subtype _) * LinearMap.toMatrix π β E.mulVecLin.rangeRestrict = E := by
    rw [← LinearMap.toMatrix_comp, LinearMap.subtype_comp_codRestrict, LinearMap.toMatrix_eq_toMatrix',
      ← toLin'_apply', LinearMap.toMatrix'_toLin']
  have h2 : LinearMap.toMatrix π β E.mulVecLin.rangeRestrict * LinearMap.toMatrix β π (Submodule.subtype _) = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id β]
    congr 1
    ext1 ⟨_, v, rfl⟩
    exact Subtype.ext (by simp [h])
  refine ⟨_, _, _, h1, h2, fun M => ?_⟩
  generalize LinearMap.toMatrix β π (Submodule.subtype _) = B at h1 h2
  generalize LinearMap.toMatrix π β E.mulVecLin.rangeRestrict = A at h1 h2
  rw [show E * M * E + (1 - E) = 1 + B * ((A * M * B - 1) * A) by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc _ B, Matrix.mul_assoc A, ← Matrix.mul_assoc B A,
      h1, Matrix.mul_assoc]; abel,
    det_one_add_mul_comm, Matrix.mul_assoc, h2, Matrix.mul_one, add_sub_cancel]
end

end PureShimura.CombinatoricsGraphNs1064.G
