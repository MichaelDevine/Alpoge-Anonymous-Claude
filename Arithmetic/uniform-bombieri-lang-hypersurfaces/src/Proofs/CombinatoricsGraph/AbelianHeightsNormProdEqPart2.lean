module
public import Proofs.CombinatoricsGraph.AbelianHeightsExpNormEq
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq670

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem norm_prod_eq_of_has_sum_lem {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_step_hyp_35838⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_step_hyp_35838]
      exact (summable_mul_of_summable_norm h0 h_step_hyp_35838).hasSum
    have hs := Summable.mul_norm h0 h_step_hyp_35838
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have mvpoly_poly_tot_deg_le_lem_206 : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_eq_hyp_9734 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext mvpoly_poly_tot_deg_le_lem_206
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (mvpoly_poly_tot_deg_le_lem_206 p)
    exact ⟨e.hasSum_iff.mp (h_eq_hyp_9734 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def matrixSumProdDef {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem sum_prod_eq_of_matrix_lem_2 {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, matrixDef_738 τ (fun j => z j + c i j) (v i) =
      exp (matrixSumProdDef τ c fun i j => (v i j : ℂ)) *
        matrixDef_738 ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [matrixDef_738, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold matrixSumProdDef
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem sum_eq_of_matrix_lem_154 {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    matrixSumProdDef τ c W = matrixSumProdDef τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have matrix_eq_lem_588 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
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
  unfold matrixSumProdDef
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def injDef_112 {m M : ℕ} (β : Fin m → CoreArithmeticNs3768 g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def combinatoricsGraphDef_368 {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def combinatoricsGraphDef_366 {m M : ℕ} (β : Fin m → CoreArithmeticNs3768 g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def matrixDef_374 {m M : ℕ} (β : Fin m → CoreArithmeticNs3768 g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def matrixDef_498 {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → CoreArithmeticNs3768 g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (matrixSumProdDef τ (matrixDef_374 β) fun i j => (combinatoricsGraphDef_366 β x i j : ℂ))

private theorem sum_eq_lem_458 {m M : ℕ} (hM : 0 < M) (β : Fin m → CoreArithmeticNs3768 g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, combinatoricsGraphDef_366 β x i j = (injDef_112 β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [combinatoricsGraphDef_366, injDef_112]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem combinatorics_graph_eq_lem_2466 {m M : ℕ} (β : Fin m → CoreArithmeticNs3768 g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    injDef_112 β (combinatoricsGraphDef_368 M x k) j = injDef_112 β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [injDef_112, combinatoricsGraphDef_368, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem combinatorics_graph_eq_of_matrix_lem_106 {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → CoreArithmeticNs3768 g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    matrixDef_498 τ β (combinatoricsGraphDef_368 M x k) = matrixDef_498 τ β x := by
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ matrixDef_374 β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, matrixDef_374]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold matrixDef_498
  rw [sum_eq_of_matrix_lem_154 hm.ne' τ (matrixDef_374 β) (fun i j => (combinatoricsGraphDef_366 β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [combinatoricsGraphDef_366, combinatoricsGraphDef_368, Pi.add_apply]
    push_cast
    ring

private def IsCoreArithmeticLePred188 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem core_arithmetic_eq_lem_13254 {N : ℕ} (hN : 0 < N) (x : ℤ) : ((IsCoreArithmeticLePred188 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem combinatorics_graph_eq_lem_3660 {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem combinatorics_graph_ne_zero_lem_116 {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def mvpolyPolyDef_860 {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → CoreArithmeticNs3768 g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // injDef_112 β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => IsCoreArithmeticLePred188 hN (injDef_112 β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨combinatoricsGraphDef_368 M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((IsCoreArithmeticLePred188 hN (injDef_112 β (combinatoricsGraphDef_368 M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [core_arithmetic_eq_lem_13254, combinatorics_graph_eq_lem_2466, congrFun p.1.2 j]
      exact combinatorics_graph_eq_lem_3660 (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨combinatoricsGraphDef_368 M x.1 (fun j => -(injDef_112 β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => IsCoreArithmeticLePred188 hN (injDef_112 β x.1 j)) = u := x.2
      rw [combinatorics_graph_eq_lem_2466, ← congrFun hx j, core_arithmetic_eq_lem_13254, Int.emod_def]
      ring⟩,
    fun j => injDef_112 β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, injDef_112 β (combinatoricsGraphDef_368 M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [combinatorics_graph_eq_lem_2466, congrFun hx j]
      exact combinatorics_graph_ne_zero_lem_116 (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [combinatoricsGraphDef_368, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [combinatoricsGraphDef_368]
    ring)

private theorem combinatorics_graph_prop_of_matrix_lem_8 {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    Siegel ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have mvpoly_poly_coeff_eq_lem_106 : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact hτ.2.smul (by positivity)

theorem sum_prod_eq_of_matrix_lem_8 {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (β : Fin m → CoreArithmeticNs3768 g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, matrixDef_900 0 M τ z (β i) =
      ∑ u, l u * matrixDef_814 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // injDef_112 β x = fun j => ((u j : ℕ) : ℤ)}, matrixDef_498 τ β x.1, fun z => ?_⟩
  have h_step_hyp_49116 := combinatorics_graph_prop_of_matrix_lem_8 hm hτ
  obtain ⟨hsum, hnorm⟩ := norm_prod_eq_of_has_sum_lem m
    (fun i (n : Fin g → ℤ) => matrixDef_738 τ (fun j => z j + matrixDef_374 β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (norm_eq_of_matrix_lem_6 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + matrixDef_374 β i j)).congr fun n => by simp [matrixDef_272]
  have hsum' : HasSum (fun x => ∏ i, matrixDef_738 τ (fun j => z j + matrixDef_374 β i j) (combinatoricsGraphDef_366 β x i))
      (∏ i, ∑' n : Fin g → ℤ, matrixDef_738 τ (fun j => z j + matrixDef_374 β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have h_log_height_hyp_62 : Summable fun x =>
      ‖∏ i, matrixDef_738 τ (fun j => z j + matrixDef_374 β i j) (combinatoricsGraphDef_366 β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, matrixDef_738 τ (fun j => z j + matrixDef_374 β i j) (combinatoricsGraphDef_366 β x i) =
      matrixDef_498 τ β x * matrixDef_738 ((m : ℂ)⁻¹ • τ) z fun j => (injDef_112 β x j : ℝ) / M := fun x => by
    rw [sum_prod_eq_of_matrix_lem_2]
    congr 2
    funext j
    exact sum_eq_lem_458 hM β x j
  have hL : ∏ i, matrixDef_900 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      matrixDef_738 τ (fun j => z j + matrixDef_374 β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [matrixDef_900, matrixSumMatrixDef_30, matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul,
      matrixDef_374]
  rw [hL, (hsum'.tsum_fiberwise fun x j => IsCoreArithmeticLePred188 hN (injDef_112 β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (mvpolyPolyDef_860 hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖matrixDef_738 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (norm_eq_of_matrix_lem_2 0 (by positivity : 0 < m * M) h_step_hyp_49116 (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [matrixDef_272]
  have coeff_ne_zero_of_val_lem : matrixDef_738 ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // injDef_112 β x = fun j => ((u j : ℕ) : ℤ)} => ‖matrixDef_498 τ β x.1‖ := by
    refine ((h_log_height_hyp_62.comp_injective Subtype.val_injective).div_const
      ‖matrixDef_738 ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (injDef_112 β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 coeff_ne_zero_of_val_lem), mul_one]
  unfold matrixDef_814
  simp only [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, matrixDef_738 τ (fun j => z j + matrixDef_374 β i j) (combinatoricsGraphDef_366 β (combinatoricsGraphDef_368 M p.1.1 p.2) i) = _
  rw [hA, combinatorics_graph_eq_of_matrix_lem_106 hm hM]
  congr 2
  funext j
  rw [combinatorics_graph_eq_lem_2466, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end Arithmetic2.AbelianHeights
