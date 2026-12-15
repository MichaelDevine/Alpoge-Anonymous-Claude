import Proofs.MatrixLinear.MatrixLinearNs2890Iff160
import Proofs.MatrixLinear.OptimalSubvarietiesLogCardSum
import Proofs.MatrixLinear.MatrixLinearNs1036MatrixLinearNs2040

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1036
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mvpoly_poly_tot_deg_le_lem_230 {σ τ : Type} {f : σ → MvPolynomial τ ℂ} {P : MvPolynomial σ ℂ} {a b : ℕ} (hP : P.totalDegree ≤ a)
    (hf : ∀ i, (f i).totalDegree ≤ b) : (bind₁ f P).totalDegree ≤ a * b := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hP)
theorem tot_deg_le_of_mvpoly_poly_lem_154 {σ l m n : Type} [Fintype m] {A : Matrix l m (MvPolynomial σ ℂ)} {B : Matrix m n (MvPolynomial σ ℂ)} {a b : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ a) (h' : ∀ i j, (B i j).totalDegree ≤ b) (i : l) (j : n) :
    ((A * B) i j).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (h' k j))
theorem MatrixLinearNs2040.deg_ne_lem {σ : Type} {a : ℕ} {P : MvPolynomial σ ℂ} (h : MatrixLinearNs2040 a fun x => eval x P) : P.totalDegree ≤ a :=
  let ⟨_, q, e⟩ := h
  MvPolynomial.funext e ▸ q

open OptimalSubvarieties.MatrixLinearNs2890 in
theorem finrank_submodule_iff_of_mvpoly_poly_lem (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ) : ∃ (L : Type) (P : L → MvPolynomial (ι × κ) ℂ),
    (∀ l, (P l).totalDegree ≤ μ + 1) ∧
    ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x)) := by
  refine ⟨(Fin (μ + 1) → ι → ℂ) × ((κ → ℂ) →ₗ[ℂ] Fin (μ + 1) → ℂ), fun p => (polynomial_rings_eq_lem_2 p.1 p.2).det, fun p => MatrixLinearNs2040.deg_ne_lem ?_,
    fun x => ⟨⟨fun h => by_contra fun c => ?_, fun h p => schemes_curves_eq_zero_lem_124 p.1 p.2 x h⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · simp only [det_apply', map_sum, map_mul, map_prod, map_intCast]
    exact MatrixLinearNs2040.core_arithmetic_prop_lem_8 fun s => ((MatrixLinearNs2040.const (a := 0) _).mul (MatrixLinearNs2040.sum_prod_mem_of_mvpoly_poly_lem (a := 1) fun i => ⟨polynomial_rings_eq_lem_2 p.1 p.2 (s i) i,
      totalDegree_finsetSum_le fun e _ => (isHomogeneous_C_mul_X _ _).totalDegree_le, fun _ => rfl⟩)).mono (by omega)
  · obtain ⟨A, hA⟩ := lin_indep_sum_eq_of_finrank_lem x (not_le.1 c)
    obtain ⟨L, hL⟩ := matrix_linear_eq_of_lin_indep_lem hA
    have : eval (fun e => x e.1 e.2) (polynomial_rings_eq_lem_2 A L).det = 0 := h (A, L)
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (polynomial_rings_eq_lem_2 A L) = 1 from Matrix.ext fun k l =>
      (sum_eq_lem_2224 A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm]), det_one] at this
    exact one_ne_zero this
  · obtain ⟨A, hA⟩ := lin_indep_sum_eq_of_finrank_lem x e.ge
    obtain ⟨L, hL⟩ := matrix_linear_eq_of_lin_indep_lem (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (polynomial_rings_eq_lem_2 (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [sum_eq_lem_2224, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, val_iff_lem_160 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (polynomial_rings_eq_lem_2 (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (mvpoly_poly_matrix_eq_lem_32 _ _ _).trans ((sum_eq_lem_2224 (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have matrix_linear_eq_lem_9940 : (eval fun e => x e.1 e.2).mapMatrix ((polynomial_rings_eq_lem_2 (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (sum_eq_lem_2224 (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have : val_iff_lem_160 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (polynomial_rings_eq_lem_2 (Fin.cons a A) L).det = 0 := h (Fin.cons a A, L)
    simp only [det_succ_row_zero, map_sum, witt_subspace_ne_zero_lem_262, map_mul, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, matrix_linear_eq_lem_9940] at this
    simp at this

theorem MvpolyPolyDerivStruct (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type)
    (R : L → MvPolynomial ((K × artinGaloisDef_1040 n × artinGaloisDef_1040 n) ⊕ EuclideanPlaneR2 n) ℂ), (∀ l, (R l).totalDegree ≤ (μ + μ' + 1) * 3) ∧ ∀ d T,
    ((∀ l, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (R l) = 0) ↔ finrankSubmoduleDef_2 (matrix_linear_eq_lem_14106 d) T ≤ μ ∧ finrankSubmoduleDef_8 (matrix_linear_eq_lem_14106 d) T ≤ μ') ∧ (finrankSubmoduleDef_2 (matrix_linear_eq_lem_14106 d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (matrix_linear_eq_lem_166 (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ matrix_linear_eq_lem_14106 d, matrixDef_792 T * Y * matrixDef_106 T = 0 →
        (matrixDef_792 Δ - matrixDef_792 0) * Y * matrixDef_106 T + matrixDef_792 T * Y * (matrixDef_106 Δ - matrixDef_106 0) ∈
          Submodule.span ℂ ((fun A : AbelianHeightsNs14 n ℂ => matrixDef_792 T * A * matrixDef_106 T) '' matrix_linear_eq_lem_14106 d)) := by
  obtain ⟨n₀, P₀, d₀, h₀⟩ := finrank_submodule_iff_of_mvpoly_poly_lem K (EuclideanPlaneR2 n) μ
  obtain ⟨n₁, P₁, d₁, h₁⟩ := finrank_submodule_iff_of_mvpoly_poly_lem K (Fin n × artinGaloisDef_1040 n ⊕ artinGaloisDef_1040 n × Fin n) μ'
  obtain ⟨L', R', H', ⟨matrixLinearDef_724, derivDef_48, h_diff_on_diff_hyp_44⟩, e⟩ : ∃ (L' : Matrix (Fin n) (artinGaloisDef_1040 n) _) (R' : Matrix (artinGaloisDef_1040 n) (Fin n) _) (H' : K → AbelianHeightsNs14 n _),
      ((∀ i j, totalDegree (L' i j) ≤ 1) ∧ (∀ i j, totalDegree (R' i j) ≤ 1) ∧ ∀ k i j, totalDegree (H' k i j) ≤ 1) ∧ ∀ d T,
      L'.map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = matrixDef_792 T ∧ R'.map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = matrixDef_106 T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (matrix_linear_eq_lem_166 T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), ⟨by
        rintro i (j | j) <;> simp [one_apply, apply_ite totalDegree], by
        rintro (i | i) j <;> simp [one_apply, apply_ite totalDegree], fun _ _ _ => (totalDegree_X _).le⟩, fun d T => ⟨by
        ext i (j | j) <;> simp [matrixDef_792, matrix_linear_eq_lem_166, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [matrixDef_106, matrix_linear_eq_lem_166, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let h_eq_hyp_6376 : ArtinGaloisNs1088 n →ₗ[ℂ] EuclideanPlaneR2 n → ℂ := ⟨⟨matrix_linear_eq_lem_166, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (artinGaloisDef_1040 n) ℂ × Matrix (artinGaloisDef_1040 n) (Fin n) ℂ →ₗ[ℂ] Fin n × artinGaloisDef_1040 n ⊕ artinGaloisDef_1040 n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective h_eq_hyp_6376 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => h_eq_hyp_6376 (matrixDef_792 T * (Matrix.of fun i j => d (p.1, i, j)) * matrixDef_106 T) p.2) (P₀ l) := fun d T l => by
    rw [matrix_linear_eq_lem_13820]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), Sum.rec
      (fun l => (mvpoly_poly_tot_deg_le_lem_230 (d₀ l) fun p => tot_deg_le_of_mvpoly_poly_lem_154 (tot_deg_le_of_mvpoly_poly_lem_154 matrixLinearDef_724 (h_diff_on_diff_hyp_44 _)) derivDef_48 _ _).trans (by omega))
      (fun l => (mvpoly_poly_tot_deg_le_lem_230 (b := 1 + 1) (d₁ l) fun ⟨_, q⟩ => by
        cases q
        exacts [tot_deg_le_of_mvpoly_poly_lem_154 matrixLinearDef_724 (h_diff_on_diff_hyp_44 _) _ _, tot_deg_le_of_mvpoly_poly_lem_154 (h_diff_on_diff_hyp_44 _) derivDef_48 _ _]).trans (by omega)), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := matrix_linear_eq_lem_7934 (f := fun A : AbelianHeightsNs14 n ℂ => matrixDef_792 T * A * matrixDef_106 T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ h_eq_hyp_6376 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, matrix_linear_le_lem_238⟩ := matrix_linear_eq_lem_7934 (f := fun A : AbelianHeightsNs14 n ℂ => (matrixDef_792 T * A, A * matrixDef_106 T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [finrankSubmoduleDef_2, finrankSubmoduleDef_8, matrix_linear_eq_lem_14106, r2, matrix_linear_le_lem_238, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, matrix_linear_eq_lem_13820]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have matrix_linear_le_lem_2040 : ∀ t : ℂ, matrixDef_792 (T + t • Δ) = matrixDef_792 T + t • (matrixDef_792 Δ - matrixDef_792 0) := fun t => by ext i (j | j) <;> simp [matrixDef_792, add_comm]
  have polynomial_rings_le_lem_1078 : ∀ t : ℂ, matrixDef_106 (T + t • Δ) = matrixDef_106 T + t • (matrixDef_106 Δ - matrixDef_106 0) := fun t => by ext (i | i) j <;> simp [matrixDef_106]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078] at h'
  generalize matrixDef_792 Δ - matrixDef_792 0 = A, matrixDef_106 Δ - matrixDef_106 0 = B, matrixDef_792 T = A₀, matrixDef_106 T = B₀ at *
  have val_iff_lem_160 : ∀ (H : AbelianHeightsNs14 n ℂ) p, HasDerivAt (fun t : ℂ => h_eq_hyp_6376 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (h_eq_hyp_6376 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (h_eq_hyp_6376 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (h_eq_hyp_6376 (A * H * B) p))).const_add (h_eq_hyp_6376 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => h_eq_hyp_6376 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (log_card_sum_le_lem (fun p : K × EuclideanPlaneR2 n => val_iff_lem_160 _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg h_eq_hyp_6376 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]

end OptimalSubvarieties.MatrixLinearNs1036
