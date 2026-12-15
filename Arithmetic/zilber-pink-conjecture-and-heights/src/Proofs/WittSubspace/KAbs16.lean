import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
import Proofs.MatrixLinear.PolynomialRingsNs1122Cone2
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.CoreArithmetic.WittSubspaceNs1056AbelianHeights260

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def absDef_16 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem matrix_linear_eq_lem_582 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    absDef_16 x l = x 0 * (of fun j => l j.succ).det := by
  rw [absDef_16, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem witt_subspace_eq_lem_2634 (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    absDef_16 (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * absDef_16 x l := by
  have h : absDef_16 (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    matrix_linear_eq_lem_582 _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem prod_prop_of_sum_lem_28 {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    absDef_16 (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * absDef_16 (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem diff_deriv_eq_lem_10 {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : PolynomialRingsNs280} {M M' k k' : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem witt_subspace_eq_lem_792 (h : D.ArtinGaloisNs1316 M k f) (e : ∀ y ∈ D.X, g y = f y) : D.ArtinGaloisNs1316 M k g := by
  refine ⟨CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ) hy), h.2 γ hγ y hy]
theorem witt_subspace_eq_lem_1868 (c : ℂ) : D.ArtinGaloisNs1316 M 0 fun _ => c := by
  exact ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem witt_subspace_eq_lem_688 (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k' g) : D.ArtinGaloisNs1316 M (k + k') fun y => f y * g y := by
  exact ⟨(CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem sum_mem_lem_1720 (c : ℂ) (h : D.ArtinGaloisNs1316 M k f) : D.ArtinGaloisNs1316 M k fun y => c * f y := by
  simpa using witt_subspace_eq_lem_688 (witt_subspace_eq_lem_1868 c) h
theorem sum_mem_lem_544 {ι : Type} (s : Finset ι) {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : ∀ i ∈ s, D.ArtinGaloisNs1316 M k (F i)) : D.ArtinGaloisNs1316 M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem sum_prod_mem_lem_230 {ι : Type} (s : Finset ι) {F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.ArtinGaloisNs1316 M (a i) (F i)) :
    D.ArtinGaloisNs1316 M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem mvpoly_poly_weighted_homog_eq_lem_16 (h : D.ArtinGaloisNs1316 M k f) (n : ℕ) : D.ArtinGaloisNs1316 M (n * k) fun y => f y ^ n := by
  simpa using sum_prod_mem_lem_230 (Finset.range n) fun _ _ => h
theorem witt_subspace_eq_of_mvpoly_poly_lem_6 {σ : Type} {wt : σ → ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ o, D.ArtinGaloisNs1316 M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.ArtinGaloisNs1316 M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine sum_mem_lem_544 _ fun μ hμ => sum_mem_lem_1720 _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact sum_prod_mem_lem_230 _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact mvpoly_poly_weighted_homog_eq_lem_16 (h o) _
theorem witt_subspace_eq_lem_1516 (h : D.ArtinGaloisNs1316 M k f) (d : M ∣ M') : D.ArtinGaloisNs1316 M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def submoduleMatrixDef : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) where
  carrier := {f | D.ComplexAnalyticNs154 f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem mvpoly_poly_tot_deg_exists_lem_30 {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (P : MvPolynomial σ K) :
    D.ComplexAnalyticNs154 fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.ComplexAnalyticNs154 fun _ => φ r from (submoduleMatrixDef D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (submoduleMatrixDef D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (submoduleMatrixDef D).mul_mem hp (h o)

variable (D) in
structure MatrixLinearNs1998 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ) : Prop where
  bs : ComplexAnalyticNs18 D β
  op : IsOpen (towerBound D β)
  IsNormLePred22 : Convex ℝ (towerBound D β)
  cp : ContinuousOn (IsConvexMeasureExistsPred2 D β) (towerBound D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ towerBound D β, IsConvexMeasureExistsPred2 D β v ∈ D.X ∧ cd (IsConvexMeasureExistsPred2 D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ towerBound D β ∧ IsConvexMeasureExistsPred2 D β (cd y) = y
variable {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}
theorem ex (h : IsMvpolyPolyValIffPred2) (hβ : ComplexAnalyticNs18 D β) : ∃ cd, MatrixLinearNs1998 D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v core_arithmetic_eq_lem_15176 => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) core_arithmetic_eq_lem_15176
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [IsConvexMeasureExistsPred2, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : MatrixLinearNs1998 D β cd)
include c
theorem MatrixLinearNs1998.artin_galois_prop_lem_1672 : D.ComplexAnalyticNs154 f ↔ DifferentiableOn ℂ (fun v => f (IsConvexMeasureExistsPred2 D β v)) (towerBound D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (deriv_eq_zero_lem D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176).congr fun v core_arithmetic_eq_lem_15176 => ?_
    rw [b _ (c.mem v core_arithmetic_eq_lem_15176).1, ← c.co _ (c.mem v core_arithmetic_eq_lem_15176).1, (c.mem v core_arithmetic_eq_lem_15176).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (IsConvexMeasureExistsPred2 D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem MatrixLinearNs1998.matrix_linear_eq_lem_6810 (h : D.ComplexAnalyticNs154 f) : AnalyticOnNhd ℂ (fun v => f (IsConvexMeasureExistsPred2 D β v)) (towerBound D β) := by
  exact fun v core_arithmetic_eq_lem_15176 => MatrixLinearNs642.MatrixLinearNs844.matrix_linear_eq_lem_6810 (c.artin_galois_prop_lem_1672.1 h) (c.op.mem_nhds core_arithmetic_eq_lem_15176)
theorem MatrixLinearNs1998.cont_eq_lem (h : D.ComplexAnalyticNs154 f) : ContinuousOn f D.X := by
  exact ((c.artin_galois_prop_lem_1672.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem MatrixLinearNs1998.deriv_eq_lem_536 (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) :
    matrix_eq_lem_36 D (β i) f y = deriv (fun s : ℂ => f (IsConvexMeasureExistsPred2 D β (cd y + s • Pi.single i 1))) 0 := by
  simp [matrix_eq_lem_36, IsConvexMeasureExistsPred2, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem MatrixLinearNs1998.has_deriv_deriv_eq_of_diff_lem_12 (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) (h : DifferentiableAt ℂ (fun v => f (IsConvexMeasureExistsPred2 D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (IsConvexMeasureExistsPred2 D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (IsConvexMeasureExistsPred2 D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem MatrixLinearNs1998.deriv_eq_lem_6 (h : D.ComplexAnalyticNs154 f) (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) :
    matrix_eq_lem_36 D (β i) f y = fderiv ℂ (fun v => f (IsConvexMeasureExistsPred2 D β v)) (cd y) (Pi.single i 1) := by
  rw [c.deriv_eq_lem_536 hy, (c.has_deriv_deriv_eq_of_diff_lem_12 hy i (c.matrix_linear_eq_lem_6810 h _ (c.inv y hy).1).differentiableAt).deriv]
theorem MatrixLinearNs1998.convex_measure_prop_lem_1812 (h : D.ComplexAnalyticNs154 f) (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) :
    HasDerivAt (fun s : ℂ => f (IsConvexMeasureExistsPred2 D β (cd y + s • Pi.single i 1))) (matrix_eq_lem_36 D (β i) f y) 0 := by
  exact c.deriv_eq_lem_6 h hy i ▸ c.has_deriv_deriv_eq_of_diff_lem_12 hy i (c.matrix_linear_eq_lem_6810 h _ (c.inv y hy).1).differentiableAt
theorem MatrixLinearNs1998.tendsto_deriv_eq_lem (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) : matrix_eq_lem_36 D (β i) f y = matrix_eq_lem_36 D (β i) g y := by
  rw [c.deriv_eq_lem_536 hy, c.deriv_eq_lem_536 hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (deriv_eq_zero_lem D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem MatrixLinearNs1998.deriv_sum_eq_of_mvpoly_poly_lem_112 {σ : Type} [Fintype σ] {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (deriv_eq_zero_lem D)) : matrix_eq_lem_36 D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * matrix_eq_lem_36 D (β i) (u · o) y := by
  rw [c.deriv_eq_lem_536 hy, (diff_deriv_eq_lem_10 (z := fun s => u (IsConvexMeasureExistsPred2 D β (cd y + s • Pi.single i 1))) (fun o => c.convex_measure_prop_lem_1812 (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem MatrixLinearNs1998.deriv_eq_zero_lem_112 (h : D.ComplexAnalyticNs154 f) (h' : D.ComplexAnalyticNs154 g) (hy : y ∈ D.X) (i : Fin (deriv_eq_zero_lem D)) :
    matrix_eq_lem_36 D (β i) (fun x => f x * g x) y = f y * matrix_eq_lem_36 D (β i) g y + g y * matrix_eq_lem_36 D (β i) f y := by
  rw [c.deriv_eq_lem_536 hy, ((c.convex_measure_prop_lem_1812 h hy i).fun_mul (c.convex_measure_prop_lem_1812 h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem MatrixLinearNs1998.sum_eq_lem_1786 {σ : Type} [Fintype σ] {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ o, D.ComplexAnalyticNs154 (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (deriv_eq_zero_lem D)) : matrix_eq_lem_36 D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * matrix_eq_lem_36 D (β i) (u · o) y := by
  rw [c.deriv_eq_lem_536 hy, (HasDerivAt.fun_sum fun o _ => (c.convex_measure_prop_lem_1812 (h o) hy i).const_mul (a o)).deriv]
theorem MatrixLinearNs1998.deriv_sum_mem_lem_4 (h : D.ComplexAnalyticNs154 f) (i : Fin (deriv_eq_zero_lem D)) : D.ComplexAnalyticNs154 (matrix_eq_lem_36 D (β i) f) := by
  refine c.artin_galois_prop_lem_1672.2 ((((c.matrix_linear_eq_lem_6810 h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v core_arithmetic_eq_lem_15176 => ?_)
  rw [c.deriv_eq_lem_6 h (c.mem v core_arithmetic_eq_lem_15176).1, (c.mem v core_arithmetic_eq_lem_15176).2]
theorem MatrixLinearNs1998.prod_eq_of_sum_lem_24 {κ : Type} [Fintype κ] {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, D.ComplexAnalyticNs154 (z · i)) (A : Fin (deriv_eq_zero_lem D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : deriv_dvd_lem D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (deriv_eq_zero_lem D + 1) → κ, (∏ j, A j (J j)) * deriv_dvd_lem D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (prod_prop_of_sum_lem_28 A (z y) fun i a => matrix_eq_lem_36 D (β a) (z · i) y)
  simp only [deriv_dvd_lem, absDef_16, c.sum_eq_lem_1786 h _ hy]
theorem MatrixLinearNs1998.matrix_det_card_eq_lem_2 {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ} (h : ∀ j, D.ComplexAnalyticNs154 (s · j)) (hg : D.ComplexAnalyticNs154 g) (hy : y ∈ D.X) :
    deriv_dvd_lem D β (fun x j => g x * s x j) y = g y ^ (deriv_eq_zero_lem D + 1) * deriv_dvd_lem D β s y := by
  refine Eq.trans ?_ (witt_subspace_eq_lem_2634 (g y) (fun a => matrix_eq_lem_36 D (β a) g y) (s y) fun j a => matrix_eq_lem_36 D (β a) (s · j) y)
  simp only [deriv_dvd_lem, absDef_16, c.deriv_eq_zero_lem_112 hg (h _) hy]
theorem MatrixLinearNs1998.polynomial_rings_eq_of_inj_prod_lem {ι : Type} [Countable ι] (F : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (h : ∀ i, D.ComplexAnalyticNs154 (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (towerBound D β) := ⟨⟨_, (c.inv _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).1⟩⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : towerBound D β | F i (IsConvexMeasureExistsPred2 D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.artin_galois_prop_lem_1672.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (IsConvexMeasureExistsPred2 D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.matrix_linear_eq_lem_6810 (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.IsNormLePred22.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 core_arithmetic_eq_lem_15176 ⟨i, hn⟩ h0⟩
theorem MatrixLinearNs1998.schemes_curves_eq_zero_of_diff_on_diff_lem (h : D.ComplexAnalyticNs154 f) (h' : D.ComplexAnalyticNs154 g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.polynomial_rings_eq_of_inj_prod_lem (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem MatrixLinearNs1998.matrix_linear_le_lem_2338 {r w Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (E : CoreArithmeticNs40 D M w z Δ) (M0 : 0 < M') (linear_recurrence_eq_lem_476 : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} (h : ∀ o, D.ArtinGaloisNs1316 M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : CoreArithmeticNs1166 D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, CombinatoricsGraphNs186 B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ deriv_eq_zero_lem D ≤ Δ') :
    CoreArithmeticNs3798 D.X wt u (deriv_eq_zero_lem D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.schemes_curves_eq_zero_of_diff_on_diff_lem (witt_subspace_eq_of_mvpoly_poly_lem_6 h a).1.1 (witt_subspace_eq_of_mvpoly_poly_lem_6 h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => witt_subspace_eq_of_mvpoly_poly_lem_6 h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (witt_subspace_eq_of_mvpoly_poly_lem_6 h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end PureShimura.PolynomialRingsNs1568.K
