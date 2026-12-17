module
public import Proofs.Matrix.MatrixComplexContinuous2
public import Proofs.Matrix.MatrixComplexExp7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem prod_lem_21 {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_step_31604⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_step_31604]
      exact (summable_mul_of_summable_norm h0 h_step_31604).hasSum
    have hs := Summable.mul_norm h0 h_step_31604
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have aux_sym_8200 : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_step_55675 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext aux_sym_8200
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (aux_sym_8200 p)
    exact ⟨e.hasSum_iff.mp (h_step_55675 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def matrixComplexSumDef_5 {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem complex_exp_of_matrix_lem {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, aux_sym_8395 τ (fun j => z j + c i j) (v i) =
      exp (matrixComplexSumDef_5 τ c fun i j => (v i j : ℂ)) *
        aux_sym_8395 ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [aux_sym_8395, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold matrixComplexSumDef_5
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem sum_eq_of_matrix_complex_lem_14 {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    matrixComplexSumDef_5 τ c W = matrixComplexSumDef_5 τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have aux_sym_2239 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold matrixComplexSumDef_5
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def auxDef_11070 {m M : ℕ} (β : Fin m → aux_sym_10374 g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def auxDef_7182 {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def auxDef_7098 {m M : ℕ} (β : Fin m → aux_sym_10374 g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def complexDef_204 {m M : ℕ} (β : Fin m → aux_sym_10374 g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def matrixComplexExpDef_17 {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → aux_sym_10374 g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (matrixComplexSumDef_5 τ (complexDef_204 β) fun i j => (auxDef_7098 β x i j : ℂ))

private theorem sum_eq_lem_150 {m M : ℕ} (hM : 0 < M) (β : Fin m → aux_sym_10374 g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, auxDef_7098 β x i j = (auxDef_11070 β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [auxDef_7098, auxDef_11070]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem aux_eq_lem_6748 {m M : ℕ} (β : Fin m → aux_sym_10374 g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    auxDef_11070 β (auxDef_7182 M x k) j = auxDef_11070 β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [auxDef_11070, auxDef_7182, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem eq_of_matrix_complex_lem_204 {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → aux_sym_10374 g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    matrixComplexExpDef_17 τ β (auxDef_7182 M x k) = matrixComplexExpDef_17 τ β x := by
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ complexDef_204 β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, complexDef_204]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold matrixComplexExpDef_17
  rw [sum_eq_of_matrix_complex_lem_14 hm.ne' τ (complexDef_204 β) (fun i j => (auxDef_7098 β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [auxDef_7098, auxDef_7182, Pi.add_apply]
    push_cast
    ring

private def auxDef_5532 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem aux_eq_lem_8511 {N : ℕ} (hN : 0 < N) (x : ℤ) : ((auxDef_5532 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem aux_eq_lem_9819 {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem aux_eq_lem_3644 {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def auxDef_8279 {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → aux_sym_10374 g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // auxDef_11070 β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => auxDef_5532 hN (auxDef_11070 β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨auxDef_7182 M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((auxDef_5532 hN (auxDef_11070 β (auxDef_7182 M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [aux_eq_lem_8511, aux_eq_lem_6748, congrFun p.1.2 j]
      exact aux_eq_lem_9819 (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨auxDef_7182 M x.1 (fun j => -(auxDef_11070 β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => auxDef_5532 hN (auxDef_11070 β x.1 j)) = u := x.2
      rw [aux_eq_lem_6748, ← congrFun hx j, aux_eq_lem_8511, Int.emod_def]
      ring⟩,
    fun j => auxDef_11070 β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, auxDef_11070 β (auxDef_7182 M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [aux_eq_lem_6748, congrFun hx j]
      exact aux_eq_lem_3644 (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [auxDef_7182, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [auxDef_7182]
    ring)

private theorem complex_of_matrix_lem_16 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    AuxNs1421 ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have aux_sym_5060 : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [aux_sym_5060]
  exact hτ.2.smul (by positivity)

theorem complex_sum_exists_of_matrix_lem {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (β : Fin m → aux_sym_10374 g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, matrixComplexMultisetDef_6 0 M τ z (β i) =
      ∑ u, l u * matrixComplexMultisetDef_4 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // auxDef_11070 β x = fun j => ((u j : ℕ) : ℤ)}, matrixComplexExpDef_17 τ β x.1, fun z => ?_⟩
  have h_step_43447 := complex_of_matrix_lem_16 hm hτ
  obtain ⟨hsum, hnorm⟩ := prod_lem_21 m
    (fun i (n : Fin g → ℤ) => aux_sym_8395 τ (fun j => z j + complexDef_204 β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (norm_of_matrix_complex_lem_3 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + complexDef_204 β i j)).congr fun n => by simp [auxDef_3497]
  have hsum' : HasSum (fun x => ∏ i, aux_sym_8395 τ (fun j => z j + complexDef_204 β i j) (auxDef_7098 β x i))
      (∏ i, ∑' n : Fin g → ℤ, aux_sym_8395 τ (fun j => z j + complexDef_204 β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have h_step_42136 : Summable fun x =>
      ‖∏ i, aux_sym_8395 τ (fun j => z j + complexDef_204 β i j) (auxDef_7098 β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, aux_sym_8395 τ (fun j => z j + complexDef_204 β i j) (auxDef_7098 β x i) =
      matrixComplexExpDef_17 τ β x * aux_sym_8395 ((m : ℂ)⁻¹ • τ) z fun j => (auxDef_11070 β x j : ℝ) / M := fun x => by
    rw [complex_exp_of_matrix_lem]
    congr 2
    funext j
    exact sum_eq_lem_150 hM β x j
  have hL : ∏ i, matrixComplexMultisetDef_6 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      aux_sym_8395 τ (fun j => z j + complexDef_204 β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [matrixComplexMultisetDef_6, matrixComplexMultisetDef_5, auxDef_3497, Multiset.map_zero, Multiset.prod_zero, one_mul,
      complexDef_204]
  rw [hL, (hsum'.tsum_fiberwise fun x j => auxDef_5532 hN (auxDef_11070 β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (auxDef_8279 hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖aux_sym_8395 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (norm_of_matrix_complex_lem_2 0 (by positivity : 0 < m * M) h_step_43447 (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [auxDef_3497]
  have aux_sym_8036 : aux_sym_8395 ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // auxDef_11070 β x = fun j => ((u j : ℕ) : ℤ)} => ‖matrixComplexExpDef_17 τ β x.1‖ := by
    refine ((h_step_42136.comp_injective Subtype.val_injective).div_const
      ‖aux_sym_8395 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (auxDef_11070 β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 aux_sym_8036), mul_one]
  unfold matrixComplexMultisetDef_4
  simp only [auxDef_3497, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, aux_sym_8395 τ (fun j => z j + complexDef_204 β i j) (auxDef_7098 β (auxDef_7182 M p.1.1 p.2) i) = _
  rw [hA, eq_of_matrix_complex_lem_204 hm hM]
  congr 2
  funext j
  rw [aux_eq_lem_6748, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end aux_sym_5167.aux_sym_6953
