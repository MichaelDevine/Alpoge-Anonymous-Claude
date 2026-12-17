import Proofs.Measure.MeasureIntegrableIntegral13

noncomputable section

open Matrix

namespace aux_sym_5167.AuxNs5459.MvpolyMatrixNs16

open aux_sym_5167.AuxNs5459

theorem eq_of_lin_indep_complex_lem_2 {m N : ℕ} (F : Fin m → AuxStruct22 N) (hF : LinearIndependent ℂ F) :
    ∃ ℓ : Fin m → AuxStruct22 N, ∀ a b, ℓ a ⬝ᵥ F b = if a = b then 1 else 0 := by
  let φ : (Fin m → ℂ) →ₗ[ℂ] AuxStruct22 N := Fintype.linearCombination ℂ F
  have aux_sym_5181 : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have := Fintype.linearIndependent_iff.mp hF x (by simpa [φ, Fintype.linearCombination_apply] using hx)
    exact funext this
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective aux_sym_5181
  refine ⟨fun a i => ψ (Pi.single i 1) a, fun a b => ?_⟩
  have h_step_16954 : ∀ v : AuxStruct22 N, (fun i => ψ (Pi.single i 1) a) ⬝ᵥ v = ψ v a := by
    intro v
    conv_rhs => rw [pi_eq_sum_univ v]
    simp only [dotProduct, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, show (fun j => if i = j then (1 : ℂ) else 0) = Pi.single i 1 from by
      ext j; simp [Pi.single_apply, eq_comm]]
  rw [h_step_16954]
  have : ψ (φ (Pi.single b 1)) = Pi.single b 1 := by
    rw [← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have hφ : φ (Pi.single b 1) = F b := by simp [φ, Fintype.linearCombination_apply, Pi.single_apply]
  rw [hφ] at this
  rw [this, Pi.single_apply]

def aux_sym_1050 {c N : ℕ} (G : Fin c → AuxStruct22 N) (aux_sym_3327 : Fin (c + 1) → Fin N) (w : AuxStruct22 N) :
    Matrix (Fin (c + 1)) (Fin (c + 1)) ℂ :=
  Matrix.of (Matrix.vecCons (fun b => w (aux_sym_3327 b)) (fun a b => G a (aux_sym_3327 b)))

theorem det_eq_lem_66 {c N : ℕ} (G : Fin c → AuxStruct22 N) (aux_sym_3327 : Fin (c + 1) → Fin N)
    (w : AuxStruct22 N) :
    (aux_sym_1050 G aux_sym_3327 w).det = w ⬝ᵥ fun k => (aux_sym_1050 G aux_sym_3327 (Pi.single k 1)).det := by
  simp only [det_succ_row_zero, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : ∀ u : AuxStruct22 N, (aux_sym_1050 G aux_sym_3327 u).submatrix Fin.succ j.succAbove =
      Matrix.of fun a b => G a (aux_sym_3327 (j.succAbove b)) := by
    intro u; ext a b; simp [aux_sym_1050]
  simp_rw [hsub]
  simp only [aux_sym_1050, of_apply, cons_val_zero, Pi.single_apply]
  simp [mul_ite, ite_mul, mul_comm, mul_assoc]

theorem matrix_det_eq_zero_of_submodule_lem_2 {c N : ℕ} (r : Fin (c + 1) → AuxStruct22 N) (s : Fin c → AuxStruct22 N)
    (hr : ∀ a, r a ∈ Submodule.span ℂ (Set.range s)) (β : Fin (c + 1) → Fin N) :
    (Matrix.of fun a b => r a (β b)).det = 0 := by
  by_contra aux_sym_6395
  have hli : LinearIndependent ℂ (fun a => fun b => r a (β b)) := by
    have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of fun a b => r a (β b))).2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 aux_sym_6395))
    simpa using this
  let π : AuxStruct22 N →ₗ[ℂ] (Fin (c + 1) → ℂ) := LinearMap.funLeft ℂ ℂ β
  have h_step_26873 : Set.range (fun a => fun b => r a (β b)) ⊆ Submodule.span ℂ (Set.range (π ∘ s)) := by
    rintro _ ⟨a, rfl⟩
    have := Submodule.mem_map_of_mem (f := π) (hr a)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hle := linearIndependent_le_span' _ hli (Set.range (π ∘ s)) h_step_26873
  have h2 : Fintype.card (Set.range (π ∘ s)) ≤ c := (Fintype.card_range_le _).trans (by simp)
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hle
  omega

theorem det_sum_eq_of_matrix_lem_28 {c N : ℕ} (A : Matrix (Fin c) (Fin N) ℂ) (B : Matrix (Fin N) (Fin c) ℂ) :
    (A * B).det = ∑ p : Fin c → Fin N, (∏ i, B (p i) i) * (Matrix.of fun a b => A a (p b)).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [of_apply, Finset.prod_mul_distrib]
  ring

theorem aux_ne_zero_lem_465 {c N : ℕ} (R : Fin c → AuxStruct22 N) (hR : LinearIndependent ℂ R) :
    ∃ α : Fin c → Fin N, (Matrix.of fun a b => R a (α b)).det ≠ 0 := by
  obtain ⟨W, hW⟩ := eq_of_lin_indep_complex_lem_2 R hR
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
  rw [det_sum_eq_of_matrix_lem_28, det_one] at this
  simp [h] at this

theorem det_sum_lem_2 {c N : ℕ} (G : Fin c → AuxStruct22 N) (α : Fin c → Fin N) (V : AuxStruct22 N)
    (hV : ∀ a, G a ⬝ᵥ V = 0) :
    ∑ i, V i • (fun k => (aux_sym_1050 G (Fin.cons i α) (Pi.single k 1)).det) =
      (Matrix.of fun a b => G a (α b)).det • V := by
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsub : ∀ (i : Fin N) (r : Fin (c + 1)),
      (aux_sym_1050 G (Fin.cons i α) (Pi.single k 1)).submatrix r.succAbove Fin.succ =
        (Matrix.of (vecCons (fun b => (Pi.single k (1 : ℂ) : AuxStruct22 N) (α b)) (fun a b => G a (α b)))).submatrix
          r.succAbove id := by
    intro i r
    ext x y
    simp only [submatrix_apply, aux_sym_1050, of_apply, id]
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
  simp only [aux_sym_1050, of_apply, Fin.cons_zero, cons_val_zero, cons_val_succ]
  simp only [h2, Finset.sum_const_zero, add_zero]
  have hS : (Matrix.of (vecCons (fun b => (Pi.single k (1 : ℂ) : AuxStruct22 N) (α b))
      (fun a b => G a (α b)))).submatrix (Fin.succAbove 0) id = Matrix.of fun a b => G a (α b) := by
    ext a b; simp [Fin.succAbove_zero]
  rw [hS]
  simp [Pi.single_apply, mul_comm]

theorem submodule_lin_indep_mem_lem_4 {N n : ℕ} (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ μ : Fin C.fld_1519 → Fin C.count, LinearIndependent ℂ (fun a => aux_sym_5438 (C.eqn (μ a)) y) ∧
      ∀ j, aux_sym_5438 (C.eqn j) y ∈ Submodule.span ℂ (Set.range fun a => aux_sym_5438 (C.eqn (μ a)) y) := by
  obtain ⟨μ, hli, h, hh, hI⟩ := C.smooth y hy.1 hy.2
  refine ⟨μ, hli, fun j => ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hI j)
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun a => MvPolynomial.eval y (q a) / MvPolynomial.eval y h, ?_⟩
  ext i
  have := congrArg (fun p => MvPolynomial.eval y (MvPolynomial.pderiv i p)) hq
  simp only [map_sum, MvPolynomial.pderiv_mul, map_add, map_mul, hy.2, mul_zero, zero_add] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_5438]
  calc ∑ c, MvPolynomial.eval y (q c) / MvPolynomial.eval y h *
          MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ c)))
      = (∑ c, MvPolynomial.eval y (q c) * MvPolynomial.eval y (MvPolynomial.pderiv i (C.eqn (μ c)))) /
          MvPolynomial.eval y h := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by rw [this, mul_div_cancel_left₀ _ hh]

theorem mvpoly_matrix_ne_zero_lem_4 {N n : ℕ} (C : Cone N n) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → MvPolynomial (Fin N) ℂ)
      (Q : ι → Fin N → Fin N → MvPolynomial (Fin N) ℂ),
      ∀ y ∈ C.aux_sym_8060, (∃ i, MvPolynomial.eval y (m i) ≠ 0) ∧
        (∀ i V, C.AuxNs410 y (Matrix.of (fun k l => MvPolynomial.eval y (Q i k l)) *ᵥ V)) ∧
        ∀ i V, C.AuxNs410 y V →
          Matrix.of (fun k l => MvPolynomial.eval y (Q i k l)) *ᵥ V = MvPolynomial.eval y (m i) • V := by
  classical
  let G : Fin C.count → Fin N → MvPolynomial (Fin N) ℂ := fun j i => MvPolynomial.pderiv i (C.eqn j)
  let m : (Fin C.fld_1519 → Fin C.count) × (Fin C.fld_1519 → Fin N) → MvPolynomial (Fin N) ℂ :=
    fun p => (Matrix.of fun a b => G (p.1 a) (p.2 b)).det
  let Q : (Fin C.fld_1519 → Fin C.count) × (Fin C.fld_1519 → Fin N) → Fin N → Fin N → MvPolynomial (Fin N) ℂ :=
    fun p k i => (Matrix.of (vecCons
      (fun b => if (Fin.cons i p.2 : Fin (C.fld_1519 + 1) → Fin N) b = k then 1 else 0)
      (fun a b => G (p.1 a) ((Fin.cons i p.2 : Fin (C.fld_1519 + 1) → Fin N) b)))).det
  refine ⟨(Fin C.fld_1519 → Fin C.count) × (Fin C.fld_1519 → Fin N), inferInstance, m, Q, ?_⟩
  intro y hy
  have hm : ∀ p, MvPolynomial.eval y (m p) = (Matrix.of fun a b => aux_sym_5438 (C.eqn (p.1 a)) y (p.2 b)).det := by
    intro p
    rw [RingHom.map_det]
    congr 1
  have hQ : ∀ p k i, MvPolynomial.eval y (Q p k i) =
      (aux_sym_1050 (fun a => aux_sym_5438 (C.eqn (p.1 a)) y) (Fin.cons i p.2) (Pi.single k 1)).det := by
    intro p k i
    rw [RingHom.map_det]
    congr 1
    ext a b
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [G, aux_sym_5438, aux_sym_1050, Pi.single_apply, apply_ite]
  have hmul : ∀ p V, Matrix.of (fun k l => MvPolynomial.eval y (Q p k l)) *ᵥ V =
      ∑ l, V l • fun k => (aux_sym_1050 (fun a => aux_sym_5438 (C.eqn (p.1 a)) y) (Fin.cons l p.2)
        (Pi.single k 1)).det := by
    intro p V
    ext k
    simp only [mulVec, dotProduct, of_apply, hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  obtain ⟨μ', hli, h_step_26873⟩ := submodule_lin_indep_mem_lem_4 C hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨α, hα⟩ := aux_ne_zero_lem_465 _ hli
    exact ⟨(μ', α), by rw [hm]; exact hα⟩
  · intro p V j
    rw [hmul, dotProduct_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [dotProduct_smul, ← det_eq_lem_66, smul_eq_mul]
    have hB : aux_sym_1050 (fun a => aux_sym_5438 (C.eqn (p.1 a)) y) (Fin.cons l p.2) (aux_sym_5438 (C.eqn j) y) =
        Matrix.of fun a b => (vecCons (aux_sym_5438 (C.eqn j) y) (fun a => aux_sym_5438 (C.eqn (p.1 a)) y) a)
          ((Fin.cons l p.2 : Fin (C.fld_1519 + 1) → Fin N) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [aux_sym_1050]
    rw [hB, matrix_det_eq_zero_of_submodule_lem_2 _ (fun a => aux_sym_5438 (C.eqn (μ' a)) y) ?_ _, mul_zero]
    intro a
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [h_step_26873]
  · intro p V hV
    rw [hmul, det_sum_lem_2 _ _ _ (fun a => hV (p.1 a)), hm]

end aux_sym_5167.AuxNs5459.MvpolyMatrixNs16
