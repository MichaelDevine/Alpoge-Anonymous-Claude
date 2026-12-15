import Proofs.MatrixLinear.HyperbolicClassesDerivSumEq

noncomputable section

open Matrix

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1116

open Arithmetic2.Hyperbolic

theorem matrix_linear_eq_of_lin_indep_lem_14 {m N : ℕ} (F : Fin m → Space2 N) (hF : LinearIndependent ℂ F) :
    ∃ ℓ : Fin m → Space2 N, ∀ a b, ℓ a ⬝ᵥ F b = if a = b then 1 else 0 := by
  let φ : (Fin m → ℂ) →ₗ[ℂ] Space2 N := Fintype.linearCombination ℂ F
  have det_exists_lem_30 : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have := Fintype.linearIndependent_iff.mp hF x (by simpa [φ, Fintype.linearCombination_apply] using hx)
    exact funext this
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective det_exists_lem_30
  refine ⟨fun a i => ψ (Pi.single i 1) a, fun a b => ?_⟩
  have h_eq_hyp_2950 : ∀ v : Space2 N, (fun i => ψ (Pi.single i 1) a) ⬝ᵥ v = ψ v a := by
    intro v
    conv_rhs => rw [pi_eq_sum_univ v]
    simp only [dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, show (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 from by
      ext j; simp [Pi.single_apply, eq_comm]]
  rw [h_eq_hyp_2950]
  have : ψ (φ (Pi.single b 1)) = Pi.single b 1 := by
    rw [← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have hφ : φ (Pi.single b 1) = F b := by simp [φ, Fintype.linearCombination_apply, Pi.single_apply]
  rw [hφ] at this
  rw [this, Pi.single_apply]

def matrixDef_92 {c N : ℕ} (G : Fin c → Space2 N) (det_ne_zero_of_lin_indep_lem : Fin (c + 1) → Fin N) (w : Space2 N) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℂ :=
  Matrix.of (Matrix.vecCons (fun b => w (det_ne_zero_of_lin_indep_lem b)) (fun a b => G a (det_ne_zero_of_lin_indep_lem b)))

theorem det_eq_lem_302 {c N : ℕ} (G : Fin c → Space2 N) (det_ne_zero_of_lin_indep_lem : Fin (c + 1) → Fin N)
    (w : Space2 N) :
    (matrixDef_92 G det_ne_zero_of_lin_indep_lem w).det = w ⬝ᵥ fun k => (matrixDef_92 G det_ne_zero_of_lin_indep_lem (Pi.single k 1)).det := by
  simp only [det_succ_row_zero, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : ∀ u : Space2 N, (matrixDef_92 G det_ne_zero_of_lin_indep_lem u).submatrix Fin.succ j.succAbove =
      Matrix.of fun a b => G a (det_ne_zero_of_lin_indep_lem (j.succAbove b)) := by
    intro u; ext a b; simp [matrixDef_92]
  simp_rw [hsub]
  simp only [matrixDef_92, of_apply, cons_val_zero, Pi.single_apply]
  simp [mul_ite, ite_mul, mul_comm, mul_assoc]

theorem matrix_det_eq_zero_of_submodule_lem {c N : ℕ} (r : Fin (c + 1) → Space2 N) (s : Fin c → Space2 N)
    (hr : ∀ a, r a ∈ Submodule.span ℂ (Set.range s)) (β : Fin (c + 1) → Fin N) :
    (Matrix.of fun a b => r a (β b)).det = 0 := by
  by_contra diff_det_eq_of_matrix_lem_6
  have hli : LinearIndependent ℂ (fun a => fun b => r a (β b)) := by
    have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun a b => r a (β b))).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6))
    simpa using this
  let π : Space2 N →ₗ[ℂ] (Fin (c + 1) → ℂ) := LinearMap.funLeft ℂ ℂ β
  have h_mem_hyp_2074 : Set.range (fun a => fun b => r a (β b)) ⊆ Submodule.span ℂ (Set.range (π ∘ s)) := by
    rintro _ ⟨a, rfl⟩
    have := Submodule.mem_map_of_mem (f := π) (hr a)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hle := linearIndependent_le_span' _ hli (Set.range (π ∘ s)) h_mem_hyp_2074
  have h2 : Fintype.card (Set.range (π ∘ s)) ≤ c := (Fintype.card_range_le _).trans (by simp)
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hle
  omega

theorem matrix_det_prod_eq_lem_72 {c N : ℕ} (A : Matrix (Fin c) (Fin N) ℂ) (B : Matrix (Fin N) (Fin c) ℂ) :
    (A * B).det = ∑ p : Fin c → Fin N, (∏ i, B (p i) i) * (Matrix.of fun a b => A a (p b)).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [of_apply, Finset.prod_mul_distrib]
  ring

theorem matrix_det_ne_zero_of_lin_indep_lem_8 {c N : ℕ} (R : Fin c → Space2 N) (hR : LinearIndependent ℂ R) :
    ∃ α : Fin c → Fin N, (Matrix.of fun a b => R a (α b)).det ≠ 0 := by
  obtain ⟨W, hW⟩ := matrix_linear_eq_of_lin_indep_lem_14 R hR
  have h1 : (Matrix.of (fun a i => R a i) * Matrix.of (fun i b => W b i)) = 1 := by
    ext a b
    have := hW b a
    simp only [dotProduct] at this
    simp only [mul_apply, of_apply, one_apply]
    simp_rw [mul_comm (R a _)]
    rw [this]
    simp [eq_comm]
  by_contra h
  simp only [not_exists, not_not] at h
  have := congrArg Matrix.det h1
  rw [matrix_det_prod_eq_lem_72, det_one] at this
  simp [h] at this

theorem matrix_det_sum_eq_lem_22 {c N : ℕ} (G : Fin c → Space2 N) (α : Fin c → Fin N) (V : Space2 N)
    (hV : ∀ a, G a ⬝ᵥ V = 0) :
    ∑ i, V i • (fun k => (matrixDef_92 G (Fin.cons i α) (Pi.single k 1)).det) =
      (Matrix.of fun a b => G a (α b)).det • V := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsub : ∀ (i : Fin N) (r : Fin (c + 1)),
      (matrixDef_92 G (Fin.cons i α) (Pi.single k 1)).submatrix r.succAbove Fin.succ =
        (Matrix.of (vecCons (fun b => (Pi.single k (1 : ℂ) : Space2 N) (α b)) (fun a b => G a (α b)))).submatrix
          r.succAbove id := by
    intro i r
    ext x y
    simp only [submatrix_apply, matrixDef_92, of_apply, id]
    generalize r.succAbove x = t
    refine Fin.cases ?_ (fun t => ?_) t <;> simp
  simp_rw [det_succ_column_zero, hsub, Finset.mul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have h2 : ∀ (a : Fin c) (s d : ℂ), ∑ i, V i * (s * G a i * d) = 0 := by
    intro a s d
    have := hV a
    simp only [dotProduct] at this
    calc ∑ i, V i * (s * G a i * d) = s * d * ∑ i, G a i * V i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  simp only [matrixDef_92, of_apply, Fin.cons_zero, cons_val_zero, cons_val_succ]
  simp only [h2, Finset.sum_const_zero, add_zero]
  have hS : (Matrix.of (vecCons (fun b => (Pi.single k (1 : ℂ) : Space2 N) (α b))
      (fun a b => G a (α b)))).submatrix (Fin.succAbove 0) id = Matrix.of fun a b => G a (α b) := by
    ext a b; simp [Fin.succAbove_zero]
  rw [hS]
  simp [Pi.single_apply, mul_comm]

theorem lin_indep_submodule_mem_lem {N n : ℕ} (C : Cone N n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ μ : Fin C.val_fld_3402 → Fin C.count, LinearIndependent ℂ (fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) ∧
      ∀ j, deriv_sum_eq_lem_42 (C.eqn j) y ∈ Submodule.span ℂ (Set.range fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y) := by
  obtain ⟨μ, hli, h, hh, hI⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hli, fun j => ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hI j)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun a => MvPolynomial.eval y (q a) / MvPolynomial.eval y h, ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hq
  simp only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, hy.2, mul_zero, zero_add] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deriv_sum_eq_lem_42]
  calc ∑ c, MvPolynomial.eval y (q c) / MvPolynomial.eval y h *
          MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ c)))
      = (∑ c, MvPolynomial.eval y (q c) * MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ c)))) /
          MvPolynomial.eval y h := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [this, mul_div_cancel_left₀ _ hh]

theorem MvpolyPolyMatrixStruct40 {N n : ℕ} (C : Cone N n) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → MvPolynomial (Fin N) ℂ)
      (Q : ι → Fin N → Fin N → MvPolynomial (Fin N) ℂ),
      ∀ y ∈ C.matrix_linear_nonempty_lem_12, (∃ i, MvPolynomial.eval y (m i) ≠ 0) ∧
        (∀ i V, C.ConvexMeasureConeNs6 y (Matrix.of (fun k l => MvPolynomial.eval y (Q i k l)) *ᵥ V)) ∧
        ∀ i V, C.ConvexMeasureConeNs6 y V →
          Matrix.of (fun k l => MvPolynomial.eval y (Q i k l)) *ᵥ V = MvPolynomial.eval y (m i) • V := by
  classical
  let G : Fin C.count → Fin N → MvPolynomial (Fin N) ℂ := fun j i => MvPolynomial.pderiv i (C.eqn j)
  let m : (Fin C.val_fld_3402 → Fin C.count) × (Fin C.val_fld_3402 → Fin N) → MvPolynomial (Fin N) ℂ :=
    fun p => (Matrix.of fun a b => G (p.1 a) (p.2 b)).det
  let Q : (Fin C.val_fld_3402 → Fin C.count) × (Fin C.val_fld_3402 → Fin N) → Fin N → Fin N → MvPolynomial (Fin N) ℂ :=
    fun p k i => (Matrix.of (vecCons
      (fun b => if (Fin.cons i p.2 : Fin (C.val_fld_3402 + 1) → Fin N) b = k then 1 else 0)
      (fun a b => G (p.1 a) ((Fin.cons i p.2 : Fin (C.val_fld_3402 + 1) → Fin N) b)))).det
  refine ⟨(Fin C.val_fld_3402 → Fin C.count) × (Fin C.val_fld_3402 → Fin N), inferInstance, m, Q, ?_⟩
  intro y hy
  have hm : ∀ p, MvPolynomial.eval y (m p) = (Matrix.of fun a b => deriv_sum_eq_lem_42 (C.eqn (p.1 a)) y (p.2 b)).det := by
    intro p
    rw [RingHom.map_det]
    congr 1
  have hQ : ∀ p k i, MvPolynomial.eval y (Q p k i) =
      (matrixDef_92 (fun a => deriv_sum_eq_lem_42 (C.eqn (p.1 a)) y) (Fin.cons i p.2) (Pi.single k 1)).det := by
    intro p k i
    rw [RingHom.map_det]
    congr 1
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [G, deriv_sum_eq_lem_42, matrixDef_92, Pi.single_apply, apply_ite]
  have hmul : ∀ p V, Matrix.of (fun k l => MvPolynomial.eval y (Q p k l)) *ᵥ V =
      ∑ l, V l • fun k => (matrixDef_92 (fun a => deriv_sum_eq_lem_42 (C.eqn (p.1 a)) y) (Fin.cons l p.2)
        (Pi.single k 1)).det := by
    intro p V
    ext k
    simp only [mulVec, dotProduct, of_apply, hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  obtain ⟨μ', hli, h_mem_hyp_2074⟩ := lin_indep_submodule_mem_lem C hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 _ hli
    exact ⟨(μ', α), by rw [hm]; exact hα⟩
  · intro p V j
    rw [hmul, dotProduct_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [dotProduct_smul, ← det_eq_lem_302, smul_eq_mul]
    have hB : matrixDef_92 (fun a => deriv_sum_eq_lem_42 (C.eqn (p.1 a)) y) (Fin.cons l p.2) (deriv_sum_eq_lem_42 (C.eqn j) y) =
        Matrix.of fun a b => (vecCons (deriv_sum_eq_lem_42 (C.eqn j) y) (fun a => deriv_sum_eq_lem_42 (C.eqn (p.1 a)) y) a)
          ((Fin.cons l p.2 : Fin (C.val_fld_3402 + 1) → Fin N) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [matrixDef_92]
    rw [hB, matrix_det_eq_zero_of_submodule_lem _ (fun a => deriv_sum_eq_lem_42 (C.eqn (μ' a)) y) ?_ _, mul_zero]
    intro a
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [h_mem_hyp_2074]
  · intro p V hV
    rw [hmul, matrix_det_sum_eq_lem_22 _ _ _ (fun a => hV (p.1 a)), hm]

end Arithmetic2.Hyperbolic.MatrixLinearNs1116
