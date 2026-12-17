import Proofs.Derivation.DerivationMvpolyMatrixIff3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.MeasureMvpolyNs9

variable {k N : ℕ}

section Algebra
variable {R : Type}

private def matrixDef_117 (g : Fin k → Fin N → R) (β : Fin k → Fin N) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b => g a (β b)

private theorem aux_eq_lem_8465 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (b : Fin k) (l : Fin N) :
    ((matrixDef_117 g β).updateCol b fun a => g a l) = matrixDef_117 g (Function.update β b l) := by
  ext a c
  by_cases h : c = b
  · subst h; simp [matrixDef_117]
  · simp [matrixDef_117, h]

variable [CommRing R]

private def detSumDef_3 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) : Fin N → R :=
  fun m => (if m = l then (matrixDef_117 g β).det else 0) -
    ∑ b, if β b = m then ((matrixDef_117 g β).updateCol b fun a => g a l).det else 0

private theorem eq_of_ring_hom_lem_146 {S : Type} [CommRing S] (f : R →+* S) (g : Fin k → Fin N → R)
    (β : Fin k → Fin N) (l m : Fin N) :
    f (detSumDef_3 g β l m) = detSumDef_3 (fun a i => f (g a i)) β l m := by
  simp only [detSumDef_3, aux_eq_lem_8465, map_sub, map_sum, apply_ite f, map_zero, RingHom.map_det]
  rfl

private theorem aux_eq_zero_lem_986 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) (a : Fin k) :
    g a ⬝ᵥ detSumDef_3 g β l = 0 := by
  have hc : ∀ b, ((matrixDef_117 g β).updateCol b fun a => g a l).det =
      (matrixDef_117 g β).cramer (fun a => g a l) b := fun b => (Matrix.cramer_apply _ _ _).symm
  have hmul : ∑ x, g a (β x) * (matrixDef_117 g β).cramer (fun a => g a l) x = (matrixDef_117 g β).det * g a l := by
    have := congrFun (Matrix.mulVec_cramer (matrixDef_117 g β) (fun a => g a l)) a
    simpa [Matrix.mulVec, dotProduct, matrixDef_117] using this
  have hswap : ∑ m, g a m * ∑ b, (if β b = m then (matrixDef_117 g β).cramer (fun a => g a l) b else 0) =
      ∑ b, g a (β b) * (matrixDef_117 g β).cramer (fun a => g a l) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_ite]
  simp only [dotProduct, detSumDef_3, hc, mul_sub, Finset.sum_sub_distrib, hswap, hmul]
  simp [mul_ite, mul_comm]

private theorem det_sum_lem_2 (g : Fin k → Fin N → R) (β : Fin k → Fin N) (V : Fin N → R)
    (hV : ∀ a, g a ⬝ᵥ V = 0) : ∑ l, V l • detSumDef_3 g β l = (matrixDef_117 g β).det • V := by
  have hc : ∀ l b, ((matrixDef_117 g β).updateCol b fun a => g a l).det =
      (matrixDef_117 g β).cramer (fun a => g a l) b := fun l b => (Matrix.cramer_apply _ _ _).symm
  have aux_sym_6647 : ∀ b, ∑ l, V l * (matrixDef_117 g β).cramer (fun a => g a l) b = 0 := by
    intro b
    have : (∑ l, V l • fun a => g a l) = 0 := by
      funext a
      simpa [Finset.sum_apply, dotProduct, mul_comm] using hV a
    have h2 := congrFun (congrArg (matrixDef_117 g β).cramer this) b
    simpa [map_sum, map_smul, Finset.sum_apply] using h2
  funext m
  have hswap : ∑ l, V l * ∑ b, (if β b = m then (matrixDef_117 g β).cramer (fun a => g a l) b else 0) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : β b = m
    · simpa [h] using aux_sym_6647 b
    · simp [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, detSumDef_3, hc, mul_sub, Finset.sum_sub_distrib, hswap]
  simp [mul_ite, mul_comm]

end Algebra


section Homogeneous
variable {σ : Type}

private theorem det_sum_of_mvpoly_lem (A : Matrix (Fin k) (Fin k) (MvPolynomial σ ℂ)) (w : Fin k → ℕ)
    (hA : ∀ a b, (A a b).IsHomogeneous (w a)) : A.det.IsHomogeneous (∑ a, w a) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have aux_sym_8200 : (∏ i, A (τ i) i).IsHomogeneous (∑ a, w a) := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => A (τ i) i) (fun i => w (τ i))
      (fun i _ => hA _ _)
    rwa [Equiv.sum_comp τ w] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · simpa [h] using aux_sym_8200
  · simpa [h, Units.smul_def] using aux_sym_8200.neg

private theorem sum_of_mvpoly_complex_lem (g : Fin k → Fin N → MvPolynomial σ ℂ) (w : Fin k → ℕ)
    (hg : ∀ a i, (g a i).IsHomogeneous (w a)) (β : Fin k → Fin N) (l m : Fin N) :
    (detSumDef_3 g β l m).IsHomogeneous (∑ a, w a) := by
  have h_step_19501 : ∀ β', (matrixDef_117 g β').det.IsHomogeneous (∑ a, w a) :=
    fun β' => det_sum_of_mvpoly_lem _ w fun a b => hg a (β' b)
  unfold detSumDef_3
  refine MvPolynomial.IsHomogeneous.sub ?_ (MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_)
  · split_ifs
    · exact h_step_19501 β
    · exact MvPolynomial.isHomogeneous_zero ..
  · split_ifs
    · rw [aux_eq_lem_8465]; exact h_step_19501 _
    · exact MvPolynomial.isHomogeneous_zero ..

end Homogeneous

private theorem eq_zero_of_lin_indep_complex_lem (g : Fin k → AuxStruct22 N) (hg : ¬ LinearIndependent ℂ g) (β : Fin k → Fin N)
    (l : Fin N) : detSumDef_3 g β l = 0 := by
  have h0 : ∀ β', (matrixDef_117 g β').det = 0 := fun β' => by
    by_contra h
    exact hg (DerivationMvpolyNs2.lin_indep_of_matrix_det_lem_3 g β' h)
  funext m
  simp [detSumDef_3, aux_eq_lem_8465, h0]

variable {n : ℕ}

theorem mvpoly_submodule_iff_lem_4 (C : Cone N n) : ∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ),
    (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.aux_sym_8060, ∀ V,
      C.AuxNs410 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l)) := by
  classical
  let d : Fin C.count → ℕ := fun j => Classical.choose (C.homogeneous j)
  have hd : ∀ j, (C.eqn j).IsHomogeneous (d j) := fun j => Classical.choose_spec (C.homogeneous j)
  let G : (Fin C.fld_1519 → Fin C.count) → Fin C.fld_1519 → Fin N → MvPolynomial (Fin N) ℂ :=
    fun μ a l => MvPolynomial.pderiv l (C.eqn (μ a))
  let deg : (Fin C.fld_1519 → Fin C.count) → ℕ := fun μ => ∑ a, (d (μ a) - 1)
  let e := Finset.univ.sup deg
  let ι := (Fin C.fld_1519 → Fin C.count) × (Fin C.fld_1519 → Fin N) × Fin N × Fin N
  let τ : ι → Fin N → MvPolynomial (Fin N) ℂ := fun q m =>
    MvPolynomial.X q.2.2.2 ^ (e - deg q.1) * detSumDef_3 (G q.1) q.2.1 q.2.2.1 m
  refine ⟨Fintype.card ι, e, fun r => τ ((Fintype.equivFin ι).symm r), ?_, ?_⟩
  · intro r m
    show (τ ((Fintype.equivFin ι).symm r) m).IsHomogeneous e
    generalize (Fintype.equivFin ι).symm r = q
    obtain ⟨μ, β, l, i⟩ := q
    have hle : deg μ ≤ e := Finset.le_sup (Finset.mem_univ μ)
    have := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (e - deg μ)).mul
      (sum_of_mvpoly_complex_lem (G μ) (fun a => d (μ a) - 1) (fun a i => (hd (μ a)).pderiv) β l m)
    rwa [Nat.sub_add_cancel hle] at this
  · intro y hy V
    have hrange : (Set.range fun r l => MvPolynomial.eval y (τ ((Fintype.equivFin ι).symm r) l)) =
        Set.range fun q l => MvPolynomial.eval y (τ q l) :=
      (Fintype.equivFin ι).symm.surjective.range_comp fun q l => MvPolynomial.eval y (τ q l)
    rw [hrange]
    have aux_sym_7047 : ∀ q : ι, (fun m => MvPolynomial.eval y (τ q m)) =
        (y q.2.2.2 ^ (e - deg q.1)) • detSumDef_3 (fun a => aux_sym_5438 (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 := by
      intro q
      funext m
      simp only [τ, map_mul, map_pow, MvPolynomial.eval_X, eq_of_ring_hom_lem_146, Pi.smul_apply, smul_eq_mul]
      rfl
    have hT : ∀ W : AuxStruct22 N, C.AuxNs410 y W ↔ W ∈ LinearMap.ker (Matrix.of fun j => aux_sym_5438 (C.eqn j) y).mulVecLin := by
      intro W
      simp [Cone.AuxNs410, funext_iff, Matrix.mulVec, dotProduct]
    constructor
    · intro hV
      obtain ⟨μ, hμ, -⟩ := DerivationMvpolyNs2.mvpoly_lin_indep_eq_zero_lem C hy
      obtain ⟨β, hβ⟩ := DerivationMvpolyNs2.det_ne_zero_lem_26 _ hμ
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra h
        exact hy.1 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
      have hsum := det_sum_lem_2 (fun a => aux_sym_5438 (C.eqn (μ a)) y) β V fun a => hV (μ a)
      have hc : y i ^ (e - deg μ) * (matrixDef_117 (fun a => aux_sym_5438 (C.eqn (μ a)) y) β).det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hi) hβ
      have hV' : V = (y i ^ (e - deg μ) * (matrixDef_117 (fun a => aux_sym_5438 (C.eqn (μ a)) y) β).det)⁻¹ •
          ∑ l, V l • fun m => MvPolynomial.eval y (τ (μ, β, l, i) m) := by
        simp_rw [aux_sym_7047, smul_comm (V _) (y i ^ _), ← Finset.smul_sum, hsum, smul_smul]
        rw [inv_mul_cancel₀ hc, one_smul]
      rw [hV']
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨(μ, β, l, i), rfl⟩
    · intro hV
      rw [hT]
      refine Submodule.span_le.2 ?_ hV
      rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, ← hT]
      show C.AuxNs410 y (fun m => MvPolynomial.eval y (τ q m))
      rw [aux_sym_7047]
      intro j
      rw [dotProduct_smul]
      by_cases hq : LinearIndependent ℂ fun a => aux_sym_5438 (C.eqn (q.1 a)) y
      · have := (DerivationMvpolyNs2.iff_of_lin_indep_complex_lem C hy q.1 hq
          (detSumDef_3 (fun a => aux_sym_5438 (C.eqn (q.1 a)) y) q.2.1 q.2.2.1)).2
          (fun a => aux_eq_zero_lem_986 (fun a => aux_sym_5438 (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 a)
        rw [this j, smul_zero]
      · rw [eq_zero_of_lin_indep_complex_lem _ hq, dotProduct_zero, smul_zero]

end aux_sym_5167.AuxNs5459.MeasureMvpolyNs9
