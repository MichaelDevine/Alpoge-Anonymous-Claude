module
public import Proofs.MatrixLinear.CurveReductionFieldSumEqMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement

section Descent

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : Type*} [Fintype n]

private theorem matrix_linear_eq_of_matrix_lem_52 (M : Matrix m n K) (x : n → L) (π : L →ₗ[K] K) :
    M.mulVec (fun j => π (x j)) = fun i => π ((M.map (algebraMap K L)).mulVec x i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem matrix_linear_eq_zero_of_matrix_lem_50 (M : Matrix m n K) (f : (n → L) →ₗ[L] L)
    (hf : ∀ y : n → K, M.mulVec y = 0 → f (fun j => algebraMap K L (y j)) = 0)
    (x : n → L) (hx : (M.map (algebraMap K L)).mulVec x = 0) : f x = 0 := by
  classical
  let b := Module.Free.chooseBasis K L
  let s := Finset.univ.biUnion fun j => (b.repr (x j)).support
  have hx' : x = ∑ β ∈ s, b β • fun j => algebraMap K L (b.repr (x j) β) := by
    ext j
    conv_lhs => rw [← b.linearCombination_repr (x j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun j => (b.repr (x j)).support) (Finset.mem_univ j))
      (fun i a => a • b i) (fun _ _ => zero_smul _ _)]
    simp [s, Finset.sum_apply, Algebra.smul_def, mul_comm]
  rw [hx', map_sum]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [map_smul, hf _ ?_, smul_zero]
  refine (matrix_linear_eq_of_matrix_lem_52 M x (b.coord β)).trans ?_
  funext i
  simp [hx]

end Descent

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

private theorem matrix_linear_eq_of_matrix_lem_926 {m n : Type*} [Fintype n] (M : Matrix m n (PolynomialRingsNs822 F H))
    (v : n → PolynomialRingsNs822 F H) (o : Ω) (i : m) :
    ((M.mulVec v) i).1 o = (M.map (PolynomialRingsNs822.value_2 o)).mulVec (fun j => (v j).1 o) i :=
  RingHom.map_mulVec (PolynomialRingsNs822.value_2 o) M v i

theorem PolynomialRingsNs822.matrix_linear_ne_zero_of_matrix_card_lem {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (PolynomialRingsNs822 F H))
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] (c : ℕ) (γ : Ω → Type) [∀ o, Finite (γ o)]
    (hγ : ∀ o, Nat.card (γ o) ≤ c) (l : ∀ o, γ o → Module.Dual (k o) (n → k o))
    (hl : ∀ o i, ∃ x : n → k o,
      (M.map fun a => algebraMap (F o) (k o) (a.1 o)).mulVec x = 0 ∧ l o i x ≠ 0) :
    ∃ x : n → PolynomialRingsNs822 F H, M.mulVec x = 0 ∧
      ∀ o i, l o i (fun j => algebraMap (F o) (k o) ((x j).1 o)) ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := PolynomialRingsNs822.submodule_eq_of_matrix_lem_8 M
  have h_ne_zero_hyp_434 : ∀ a, M.mulVec (z a) = 0 := by
    intro a
    funext i
    apply Subtype.ext
    funext o
    have hmem : (fun j => (z a j).1 o) ∈ LinearMap.ker (M.map (PolynomialRingsNs822.value_2 o)).mulVecLin :=
      hz o ▸ Submodule.subset_span ⟨a, rfl⟩
    rw [matrix_linear_eq_of_matrix_lem_926, LinearMap.mem_ker, Matrix.mulVecLin_apply] at *
    simpa using congrFun hmem i
  have hla : ∀ o i, ∃ a, l o i (fun j => algebraMap (F o) (k o) ((z a j).1 o)) ≠ 0 := by
    intro o i
    by_contra! h0
    obtain ⟨x, hx, h_step_hyp_15620⟩ := hl o i
    refine h_step_hyp_15620 (matrix_linear_eq_zero_of_matrix_lem_50 (M.map (PolynomialRingsNs822.value_2 o)) (l o i) (fun y hy => ?_) x hx)
    have hy' : y ∈ Submodule.span (F o) (Set.range fun a j => (z a j).1 o) := by
      rw [hz o]; exact hy
    let g : (n → F o) →ₗ[F o] k o :=
      (l o i).restrictScalars (F o) ∘ₗ LinearMap.pi fun j => Algebra.linearMap (F o) (k o) ∘ₗ LinearMap.proj j
    have hg : Submodule.span (F o) (Set.range fun a j => (z a j).1 o) ≤ LinearMap.ker g :=
      Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h0 a)
    exact hg hy'
  let D := Fintype.card n
  let e : n → ℕ := fun a => (Fintype.equivFin n a : ℕ)
  have he : Function.Injective e := fun a b h => (Fintype.equivFin n).injective (Fin.ext h)
  let y : Fin (c * D + 1) → n → PolynomialRingsNs822 F H := fun t j => ∑ a, ((t : ℕ) ^ e a : PolynomialRingsNs822 F H) * z a j
  have h_step_hyp_61512 : ∀ t, M.mulVec (y t) = 0 := by
    intro t
    have : y t = ∑ a, ((t : ℕ) ^ e a : PolynomialRingsNs822 F H) • z a := by
      ext j; simp [y, Finset.sum_apply]
    simp [this, Matrix.mulVec_sum, Matrix.mulVec_smul, h_ne_zero_hyp_434]
  have ht : ∀ o, ∃ t : Fin (c * D + 1), ∀ i, l o i (fun j => algebraMap (F o) (k o) ((y t j).1 o)) ≠ 0 := by
    intro o
    have := Fintype.ofFinite (γ o)
    have : CharZero (k o) := charZero_of_injective_algebraMap (algebraMap (F o) (k o)).injective
    let Q : γ o → Polynomial (k o) := fun i =>
      ∑ a, Polynomial.monomial (e a) (l o i (fun j => algebraMap (F o) (k o) ((z a j).1 o)))
    have hQ : ∀ i, Q i ≠ 0 := by
      intro i hQi
      obtain ⟨a, ha⟩ := hla o i
      apply ha
      have := congrArg (fun p => p.coeff (e a)) hQi
      simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he.eq_iff] using this
    have IsPolyCoeffNatDegLePred6 : (∏ i, Q i).natDegree < Fintype.card (Fin (c * D + 1)) := by
      rw [Fintype.card_fin]
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_prod_le _ _).trans ?_)
      calc ∑ i, (Q i).natDegree ≤ ∑ _i : γ o, D :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ =>
              (Polynomial.natDegree_monomial_le _).trans (Fin.is_lt _).le
        _ = Fintype.card (γ o) * D := by simp
        _ ≤ c * D := Nat.mul_le_mul_right _ (by rw [← Nat.card_eq_fintype_card]; exact hγ o)
    obtain ⟨t, h_step_hyp_22374⟩ : ∃ t : Fin (c * D + 1), (∏ i, Q i).eval ((t : ℕ) : k o) ≠ 0 := by
      by_contra! h0
      exact Finset.prod_ne_zero_iff.2 (fun i _ => hQ i)
        (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
          (Nat.cast_injective.comp Fin.val_injective) h0 IsPolyCoeffNatDegLePred6)
    refine ⟨t, fun i => ?_⟩
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at h_step_hyp_22374
    convert h_step_hyp_22374 i (Finset.mem_univ _) using 1
    have core_arithmetic_eq_lem_15176 : (fun j => algebraMap (F o) (k o) ((y t j).1 o)) =
        ∑ a, ((t : ℕ) : k o) ^ e a • fun j => algebraMap (F o) (k o) ((z a j).1 o) := by
      ext j
      change algebraMap (F o) (k o) (PolynomialRingsNs822.value_2 o (∑ a, _)) = _
      simp [Finset.sum_apply]
    simp [core_arithmetic_eq_lem_15176, Q, Polynomial.eval_finsetSum, mul_comm]
  choose t ht using ht
  refine ⟨fun j => ⟨fun o => (y (t o) j).1 o, PolynomialRingsNs822.schemes_curves_exists_lem_242 (fun t => y t j) t⟩, ?_,
    fun o i => ht o i⟩
  funext i
  apply Subtype.ext
  funext o
  have := matrix_linear_eq_of_matrix_lem_926 M (y (t o)) o i
  rw [h_step_hyp_61512] at this
  rw [matrix_linear_eq_of_matrix_lem_926]
  simpa using this.symm

private structure MatrixCardStruct20 (m n : Type) [Fintype n] (c : ℕ) : Type 1 where
  F : Type
  [polynomialRingsDef_528 : Field F]
  [sum_exists_of_lin_indep_lem : NumberField F]
  k : Type
  [val_fld_2910 : Field k]
  [alg : Algebra F k]
  M : Matrix m n F
  B : ℝ
  hB : 0 ≤ B
  hM : ∀ i j, ht (M i j) ≤ B
  γ : Type
  [fin : Finite γ]
  hγ : Nat.card γ ≤ c
  l : γ → Module.Dual k (n → k)
  hl : ∀ i, ∃ x : n → k, (M.map (algebraMap F k)).mulVec x = 0 ∧ l i x ≠ 0

attribute [local instance] MatrixCardStruct20.polynomialRingsDef_528 MatrixCardStruct20.sum_exists_of_lin_indep_lem MatrixCardStruct20.val_fld_2910 MatrixCardStruct20.alg
  MatrixCardStruct20.fin

theorem matrix_linear_ne_zero_of_matrix_card_lem (m n : Type) [Fintype m] [Fintype n] (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (k : Type) [Field k] [Algebra F k] (M : Matrix m n F) (B : ℝ), 0 ≤ B →
      (∀ i j, ht (M i j) ≤ B) → ∀ (γ : Type) [Finite γ], Nat.card γ ≤ c → ∀ l : γ → Module.Dual k (n → k),
      (∀ i, ∃ x : n → k, (M.map (algebraMap F k)).mulVec x = 0 ∧ l i x ≠ 0) →
      ∃ x : n → F, M.mulVec x = 0 ∧ (∀ j, ht (x j) ≤ C * (B + 1)) ∧
        ∀ i, l i (fun j => algebraMap F k (x j)) ≠ 0 := by
  let M' : Matrix m n (PolynomialRingsNs822 (fun d : MatrixCardStruct20 m n c => d.F) fun d => d.B) := fun i j =>
    ⟨fun d => d.M i j, 1, fun d => (d.hM i j).trans (by rw [one_mul]; exact le_max_right 1 d.B)⟩
  obtain ⟨x, hx, hxl⟩ := PolynomialRingsNs822.matrix_linear_ne_zero_of_matrix_card_lem M' (fun d => d.k) c (fun d => d.γ) (fun d => d.hγ)
    (fun d => d.l) (fun d i => d.hl i)
  obtain ⟨C, hC, h_eq_hyp_6460⟩ := PolynomialRingsNs822.witt_subspace_exists_lem_6 x
  refine ⟨C, hC, fun F _ _ k _ _ M B hB hM γ _ hγ l hl => ?_⟩
  let d : MatrixCardStruct20 m n c :=
    { F := F, k := k, M := M, B := B, hB := hB, hM := hM, γ := γ, hγ := hγ, l := l, hl := hl }
  refine ⟨fun j => (x j).1 d, ?_, fun j => (h_eq_hyp_6460 j d).trans ?_, hxl d⟩
  · funext i
    have := matrix_linear_eq_of_matrix_lem_926 M' x d i
    rw [hx] at this
    exact this.symm
  · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hC

theorem PolynomialRingsNs822.matrix_linear_eq_of_matrix_lem_276 {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (PolynomialRingsNs822 F H)) (b : m → PolynomialRingsNs822 F H)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)]
    (h : ∀ o, ∃ x : n → k o, (M.map fun a => algebraMap (F o) (k o) (a.1 o)).mulVec x =
      fun i => algebraMap (F o) (k o) ((b i).1 o)) :
    ∃ x : n → PolynomialRingsNs822 F H, M.mulVec x = b := by
  refine PolynomialRingsNs822.matrix_linear_prop_of_mvpoly_poly_lem_418 M b fun o => ?_
  obtain ⟨x, hx⟩ := h o
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (F o) (k o), φ 1 ≠ 0 := by
    by_contra! h'
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (F o) (1 : k o)).1 h')
  refine ⟨fun j => ((φ 1)⁻¹ • φ) (x j), ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_52]
  funext i
  change ((φ 1)⁻¹ • φ) (((M.map fun a => algebraMap (F o) (k o) (a.1 o))).mulVec x i) = _
  rw [hx]
  dsimp only
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  simp [hφ]

end Arithmetic2.CurveReduction
