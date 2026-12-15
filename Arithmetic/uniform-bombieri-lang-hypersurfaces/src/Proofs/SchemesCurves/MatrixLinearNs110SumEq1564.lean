import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Finset

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

private lemma sum_eq_lem_1564 (E : Derivation k K K) {w : K} {c z : Fin n → K}
    (h : KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) :
    E w = ∑ i, c i * E (z i) := by
  have := congrArg E.liftKaehlerDifferential h
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D] using this

private lemma schemes_curves_eq_zero_lem_116 {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    {z : Fin n → K} {a : Fin n → ℕ} (hc : ProdSumProdStruct k y A z a) (E : Derivation k K K)
    (hE : ∀ i, E (z i) = 0) : E = 0 := by
  have hA : ∀ w ∈ A, E w = 0 := by
    intro w hw
    obtain ⟨c, -, h_step_hyp_22396⟩ := hc.span w hw
    simp [sum_eq_lem_1564 E h_step_hyp_22396, hE]
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective A x
  simp [Derivation.leibniz_div, hA _ u.2, hA _ v.2]

private lemma schemes_curves_ne_zero_lem_8 {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    (D : Module.Basis (Fin n) K (Derivation k K K)) {z : Fin n → K} {a : Fin n → ℕ}
    (hc : ProdSumProdStruct k y A z a) : matrix_linear_eq_lem_128 D z ≠ 0 := by
  intro h0
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (show (Matrix.of fun i j => D j (z i)).det = 0 from h0)
  apply core_arithmetic_eq_lem_15176
  have hE : (∑ j, v j • D j) = 0 := by
    apply schemes_curves_eq_zero_lem_116 hc
    intro i
    have := congrFun h_step_hyp_61964 i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext j
  exact Fintype.linearIndependent_iff.mp D.linearIndependent v hE j

private lemma schemes_curves_eq_lem_200 {z : Fin n → K} (D : Fin n → Derivation k K K)
    (h : matrix_linear_eq_lem_128 D z ≠ 0) : ∃ δ : Fin n → Derivation k K K, ∀ i m, δ i (z m) = if m = i then 1 else 0 := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D j (z i) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  refine ⟨fun i => ∑ j, M⁻¹ j i • D j, fun i m => ?_⟩
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) m) i
  simpa [Matrix.mul_apply, Matrix.one_apply, hM, mul_comm] using this

private lemma sum_eq_lem_2520 {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K} {a : Fin n → ℕ}
    (hc : ProdSumProdStruct k y A z a) {δ : Fin n → Derivation k K K}
    (hδ : ∀ i m, δ i (z m) = if m = i then 1 else 0) {w : K} (hw : w ∈ A) :
    (∀ i, δ i w ∈ A) ∧ ∀ E : Derivation k K K, E w = ∑ i, δ i w * E (z i) := by
  obtain ⟨c, h_step_hyp_61688, h_step_hyp_22396⟩ := hc.span w hw
  have key : ∀ i, δ i w = c i := fun i => by
    rw [sum_eq_lem_1564 (δ i) h_step_hyp_22396]
    simp [hδ]
  exact ⟨fun i => key i ▸ h_step_hyp_61688 i, fun E => by simp_rw [key]; exact sum_eq_lem_1564 E h_step_hyp_22396⟩

private lemma det_mem_of_matrix_lem_20 {A : Subalgebra k K} (C : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, C i j ∈ A) : C.det ∈ A := by
  have := RingHom.map_det (algebraMap A K) (Matrix.of fun i j => (⟨C i j, h i j⟩ : A))
  have e : (algebraMap A K).mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : A)) = C := by
    ext; rfl
  rw [e] at this
  rw [← this]
  exact SetLike.coe_mem _

private lemma card_sum_eq_lem_12 (r : K) (x : Fin d → K) :
    abelian_heights_eq_lem_3072 (fun j => r * x j) = r ^ (∑ i : Fin d, (univ.erase i).card) * abelian_heights_eq_lem_3072 x := by
  simp only [abelian_heights_eq_lem_3072, ← mul_sub, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private lemma sum_prod_ne_zero_of_inj_lem {x : Fin d → K} (hx : Function.Injective x) : abelian_heights_eq_lem_3072 x ≠ 0 := by
  simp only [abelian_heights_eq_lem_3072, prod_ne_zero_iff, mem_univ, mem_erase, ne_eq, sub_eq_zero]
  intro i _ j hji h
  exact hji.1 (hx h).symm

private lemma sum_prod_eq_lem_132 (E : Derivation k K K) (x : Fin n → K) (b : Fin n → ℕ)
    (hx : ∀ i, x i ≠ 0) : E (∏ i, x i ^ b i) = (∏ i, x i ^ b i) * ∑ i, b i * E (x i) / x i := by
  suffices ∀ s : Finset (Fin n),
      E (∏ i ∈ s, x i ^ b i) = (∏ i ∈ s, x i ^ b i) * ∑ i ∈ s, b i * E (x i) / x i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow]
    have hxj := hx j
    rcases hb : b j with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

private lemma prod_mem_of_inj_lem {y : Fin d → K} (hy : Function.Injective y) {A : Subalgebra k K}
    {z z' : Fin n → K} {a a' : Fin n → ℕ} (hc : ProdSumProdStruct k y A z a) (hc' : ProdSumProdStruct k y A z' a') :
    (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i ∈ A := by
  obtain ⟨l, hl, -, h1, -⟩ := hc.monomial
  obtain ⟨l', hl', h_mem_hyp_4318, -, h2'⟩ := hc'.monomial
  have hinj : Function.Injective fun j => y j / y l := fun i j h => hy ((div_left_inj' hl).mp h)
  have hg0 := sum_prod_ne_zero_of_inj_lem hinj
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hr0 : y l / y l' ≠ 0 := div_ne_zero hl hl'
  have hg : abelian_heights_eq_lem_3072 (fun j => y j / y l') =
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * abelian_heights_eq_lem_3072 (fun j => y j / y l) := by
    rw [← card_sum_eq_lem_12]
    congr 1
    funext j
    field_simp
  have e : (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i = (∏ i, z' i ^ a' i) / abelian_heights_eq_lem_3072 (fun j => y j / y l') *
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * (abelian_heights_eq_lem_3072 (fun j => y j / y l) / ∏ i, z i ^ a i) := by
    rw [hg]
    field_simp
  rw [e]
  exact mul_mem (mul_mem h2' (pow_mem (h_mem_hyp_4318 l) _)) h1

private lemma schemes_curves_mem_of_sum_lem {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K}
    {a : Fin n → ℕ} (hc : ProdSumProdStruct k y A z a) {t : Fin n → K} (ht : ∀ m, t m ∈ A)
    (hS : ∑ m, t m / z m ∈ A) (j : Fin n) : t j / z j ∈ A := by
  apply hc.coprime j (t j) (ht j)
  have e2 : ∑ m ∈ univ.erase j, t m / z m * ∏ p ∈ univ.erase j, z p =
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_prod_erase _ _ hm]
    field_simp [(hc.mem m).2]
  have e : t j * (∏ m ∈ univ.erase j, z m) / z j = (∑ m, t m / z m) * (∏ m ∈ univ.erase j, z m) -
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    rw [← e2, ← add_sum_erase (s := univ) (f := fun m => t m / z m) (mem_univ j), add_mul, sum_mul]
    ring
  rw [e]
  exact sub_mem (mul_mem hS (prod_mem fun m _ => (hc.mem m).1))
    (sum_mem fun m _ => mul_mem (ht m) (prod_mem fun p _ => (hc.mem p).1))

theorem schemes_curves_eq_lem_196 : InjStruct28 := by
  intro k K _ _ _ _ n d y A _ D z z' a a' hy hc hc'
  have matrix_eq_zero_lem_168 := schemes_curves_ne_zero_lem_8 D hc
  obtain ⟨δ, hδ⟩ := schemes_curves_eq_lem_200 (⇑D) matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_5150 := fun w (hw : w ∈ A) => sum_eq_lem_2520 hc hδ hw
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun m i => δ i (z' m) with hC
  have hCA : ∀ m i, C m i ∈ A := fun m i => (matrix_linear_eq_lem_5150 _ (hc'.mem m).1).1 i
  have hM : matrix_linear_eq_lem_128 D z' = C.det * matrix_linear_eq_lem_128 D z := by
    unfold matrix_linear_eq_lem_128
    rw [← Matrix.det_mul]
    congr 1
    ext m j
    simp [C, Matrix.mul_apply, (matrix_linear_eq_lem_5150 _ (hc'.mem m).1).2 (D j)]
  refine ⟨matrix_eq_zero_lem_168, by rw [hM, mul_div_cancel_right₀ _ matrix_eq_zero_lem_168]; exact det_mem_of_matrix_lem_20 C hCA, ?_⟩
  set ρ : Fin n → K := fun i => if 0 < a i then z i else 1 with h_step_hyp_49854
  set ρ' : Fin n → K := fun i => if 0 < a' i then z' i else 1 with h_step_hyp_16106
  have h_step_hyp_8784 : MatrixLinearNs72 a z = ∏ i, ρ i := prod_filter _ _
  have h_step_hyp_34442 : MatrixLinearNs72 a' z' = ∏ i, ρ' i := prod_filter _ _
  have h_lt_hyp_894 : ∀ i, ρ i ≠ 0 := fun i => by
    simp only [h_step_hyp_49854]; split_ifs
    exacts [(hc.mem i).2, one_ne_zero]
  have h_lt_hyp_1078 : ∀ i, ρ' i ≠ 0 := fun i => by
    simp only [h_step_hyp_16106]; split_ifs
    exacts [(hc'.mem i).2, one_ne_zero]
  have h_le_hyp_9082 : ∀ i, ρ i ∈ A := fun i => by
    simp only [h_step_hyp_49854]; split_ifs
    exacts [(hc.mem i).1, one_mem _]
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hP' : ∏ i, z' i ^ a' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc'.mem i).2
  have hf := prod_mem_of_inj_lem hy hc hc'
  have hf' := prod_mem_of_inj_lem hy hc' hc
  have key : ∀ m i, 0 < a' m → δ i (z' m) * ρ i / z' m ∈ A := by
    intro m i ha'
    set E : Derivation k K K := ρ i • δ i with h_step_hyp_46612
    have h_step_hyp_60436 : ∀ w, E w = ρ i * δ i w := fun w => by simp [h_step_hyp_46612]
    have h_step_hyp_8266 : ∀ w ∈ A, E w ∈ A := fun w hw => by
      rw [h_step_hyp_60436]; exact mul_mem (h_le_hyp_9082 i) ((matrix_linear_eq_lem_5150 w hw).1 i)
    have h_log_le_hyp_12 : E (∏ j, z j ^ a j) / ∏ j, z j ^ a j = a i * ρ i / z i := by
      rw [sum_prod_eq_lem_132 E z a fun j => (hc.mem j).2, mul_div_cancel_left₀ _ hP]
      simp [h_step_hyp_60436, hδ, ite_div]
    have h_mem_hyp_3242 : (a i : K) * ρ i / z i ∈ A := by
      by_cases hai : 0 < a i
      · have : (a i : K) * ρ i / z i = a i := by
          simp only [h_step_hyp_49854, hai, ↓reduceIte]; field_simp [(hc.mem i).2]
        rw [this]; exact natCast_mem _ _
      · have : a i = 0 := by omega
        simp [this]
    have hS : ∑ j, (a' j : K) * E (z' j) / z' j ∈ A := by
      have h_prod_eq_hyp_12 := E.leibniz ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) (∏ j, z j ^ a j)
      rw [div_mul_cancel₀ _ hP, smul_eq_mul, smul_eq_mul] at h_prod_eq_hyp_12
      have e : ∑ j, (a' j : K) * E (z' j) / z' j = E (∏ j, z j ^ a j) / (∏ j, z j ^ a j) +
          E ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) * ((∏ j, z j ^ a j) / ∏ j, z' j ^ a' j) := by
        rw [← mul_div_cancel_left₀ (∑ j, (a' j : K) * E (z' j) / z' j) hP',
          ← sum_prod_eq_lem_132 E z' a' fun j => (hc'.mem j).2, h_prod_eq_hyp_12]
        field_simp
      rw [e, h_log_le_hyp_12]
      exact add_mem h_mem_hyp_3242 (mul_mem (h_step_hyp_8266 _ hf) hf')
    have ht := schemes_curves_mem_of_sum_lem hc' (t := fun j => (a' j : K) * E (z' j))
      (fun j => mul_mem (natCast_mem _ _) (h_step_hyp_8266 _ (hc'.mem j).1)) hS m
    have log_height_abs_le_lem : ((a' m : ℕ) : K) ≠ 0 := by
      rw [← map_natCast (algebraMap k K)]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ha'.ne')
    have hinv : ((a' m : ℕ) : K)⁻¹ ∈ A := by
      rw [← map_natCast (algebraMap k K), ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have e : δ i (z' m) * ρ i / z' m = ((a' m : ℕ) : K)⁻¹ * ((a' m : K) * E (z' m) / z' m) := by
      rw [h_step_hyp_60436]; field_simp
    rw [e]
    exact mul_mem hinv ht
  have entry : ∀ m i, (ρ' m)⁻¹ * C m i * ρ i ∈ A := by
    intro m i
    by_cases ha' : 0 < a' m
    · have e : (ρ' m)⁻¹ * C m i * ρ i = δ i (z' m) * ρ i / z' m := by
        simp only [h_step_hyp_16106, ha', ↓reduceIte, hC, Matrix.of_apply]; field_simp [(hc'.mem m).2]
      rw [e]; exact key m i ha'
    · simp only [h_step_hyp_16106, ha', ↓reduceIte, inv_one, one_mul]
      exact mul_mem (hCA m i) (h_le_hyp_9082 i)
  have coreArithmeticDef_782 : matrix_linear_eq_lem_128 D z' / MatrixLinearNs72 a' z' / (matrix_linear_eq_lem_128 D z / MatrixLinearNs72 a z) =
      (Matrix.diagonal (fun m => (ρ' m)⁻¹) * C * Matrix.diagonal ρ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hM, h_step_hyp_8784, h_step_hyp_34442,
      prod_inv_distrib]
    have h1 : ∏ i, ρ i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_lt_hyp_894 i
    have h2 : ∏ i, ρ' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_lt_hyp_1078 i
    field_simp
  rw [coreArithmeticDef_782]
  apply det_mem_of_matrix_lem_20
  intro m i
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using entry m i

end Arithmetic2.MilnorWood.MatrixLinearNs110
