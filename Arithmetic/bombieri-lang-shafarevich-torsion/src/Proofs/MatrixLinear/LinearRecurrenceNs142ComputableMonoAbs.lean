import Proofs.ArtinGalois.LinearRecurrenceNs142MatrixLinearNs466

namespace LinearRecurrenceNs142

open Matrix

theorem computable_mono_abs_exists_lem : ∃ F, Computable F ∧ Monotone F ∧ ∀ (K : Type) [Field K] [CharZero K],
    X.FilteredRingGrading (fun n => {z : K | MatrixLinearNs466 n z}) F := by
  obtain ⟨Φ, c, h⟩ := artin_galois_exists_lem_700
  obtain ⟨F, a, b, d⟩ := X.core_arithmetic_eq_lem_13310 c.1
  exact ⟨F, a, b, fun K _ _ => d K _ (fun k z a => MatrixLinearNs466.mono a k) (fun a k l => artin_galois_eq_lem_892 k l)
    fun n a b p q => ⟨(h K n a b p q).1, (h K n a b p q).2.2.1⟩⟩

theorem poly_coeff_nat_deg_exists_lem : ∃ Φ, CoreArithmeticNs158 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P.natDegree ≤ n → (∀ i, MatrixLinearNs466 n (P.coeff i)) → MatrixLinearNs466 n z → MatrixLinearNs466 (Φ n) (P.eval z) := by
  obtain ⟨F, cF, -, hF⟩ := computable_mono_abs_exists_lem
  obtain ⟨Φ, c, h⟩ := core_arithmetic_exists_of_computable_lem_2 (Φ := fun n => F (F (F n))) (by fun_prop)
  exact ⟨Φ, c, fun K _ _ n P z d s k => MatrixLinearNs466.mono ((hF K).eval ⟨d, s⟩ k) (h n n le_rfl)⟩

theorem matrix_linear_prop_of_matrix_card_lem {K : Type} [Field K] {F : ℕ → ℕ} (h : X.FilteredRingGrading (fun n => {z : K | MatrixLinearNs466 n z}) F) {n : ℕ} {ι κ μ : Type} [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix κ μ K} (c : Fintype.card κ ≤ n) (a : ∀ i j, MatrixLinearNs466 n (A i j))
    (b : ∀ i j, MatrixLinearNs466 n (B i j)) (i j) : MatrixLinearNs466 (F (F n)) ((A * B) i j) :=
  h.sum Finset.univ (c.trans (by have := h.le n; omega)) fun k _ => h.mul (a i k) (b k j)

theorem matrix_linear_prop_lem_2588 {K : Type} [Field K] [CharZero K] {n : ℕ} {p : Prop} [Decidable p] :
    MatrixLinearNs466 (n + 1) (if p then 1 else 0 : K) := by
  split_ifs
  · simpa using artin_galois_ne_zero_lem_292 (K := K) (n := n + 1) (q := 1) (by simp) (by simp)
  · simpa using artin_galois_ne_zero_lem_292 (K := K) (n := n + 1) (q := 0) (by simp) (by simp)

theorem matrix_det_card_exists_lem_2 : ∃ Φ, CoreArithmeticNs158 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K),
    Fintype.card ι ≤ n → (∀ i j, MatrixLinearNs466 n (A i j)) → MatrixLinearNs466 (Φ n) A.det ∧ (∀ i j, MatrixLinearNs466 (Φ n) (A⁻¹ i j)) ∧
      ∀ (x : K) (y : ι → K), y ≠ 0 → A *ᵥ y = x • y → MatrixLinearNs466 (Φ n) x := by
  obtain ⟨F, cF, mF, hF⟩ := computable_mono_abs_exists_lem
  obtain ⟨F', h_eq_hyp_8074, -, hF'⟩ := X.computable_mono_exists_lem cF
  obtain ⟨G, h_le_hyp_10430⟩ : ∃ G : ℕ → ℕ, G = fun n => F (F (F n) + n.factorial) := ⟨_, rfl⟩
  obtain ⟨G', h_step_hyp_49790⟩ : ∃ G : ℕ → ℕ, G = fun n => F' (F' (F' n) + n.factorial) := ⟨_, rfl⟩
  have cG : Computable G := by rw [h_le_hyp_10430]; fun_prop
  have h_computable_hyp_64 : Computable G' := by rw [h_step_hyp_49790]; fun_prop
  obtain ⟨R, matrixDef_284, hR⟩ := poly_coeff_nat_deg_exists_lem_2
  have h_eq_hyp_1060 := matrixDef_284.1
  obtain ⟨Φ, c, h⟩ := core_arithmetic_exists_of_computable_lem_2 (Φ := fun n => F (G (n + 1)) + R (G' (F' (F' (F' (n + 1))))))
    (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι _ _ A k a => ?_⟩
  replace hF := hF K
  replace hF' := hF' K _ hF
  have hG (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (hc : Fintype.card κ ≤ n)
      (hM : ∀ i j, MatrixLinearNs466 n (M i j)) : MatrixLinearNs466 (G n) M.det := by
    rw [h_le_hyp_10430]; exact hF.det n κ M hc hM
  have hG' (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (Polynomial K))
      (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ X.MatrixLinearNs2040 (fun n => {z : K | MatrixLinearNs466 n z}) n) :
      M.det ∈ X.MatrixLinearNs2040 (fun n => {z : K | MatrixLinearNs466 n z}) (G' n) := by
    rw [h_step_hyp_49790]; exact hF'.det n κ M hc hM
  have l := h n n le_rfl
  have a' : ∀ i j, MatrixLinearNs466 (n + 1) (A i j) := fun i j => (a i j).mono (by omega)
  have d : MatrixLinearNs466 (G (n + 1)) A.det := hG _ ι A (by omega) a'
  refine ⟨MatrixLinearNs466.mono (hF.up d) (by omega), fun i j => ?_, fun x y sumDef_200 e => ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine MatrixLinearNs466.mono (hF.mul d.core_arithmetic_eq_lem_90.1 (hG _ ι _ (by omega) fun s t => ?_)) (by omega)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; exact matrix_linear_prop_lem_2588
    · exact a' s t
  · have m := hG' (F' (F' (F' (n + 1)))) ι (charmatrix A) (by
      have := hF'.le (n + 1)
      have := hF'.le (F' (n + 1))
      have := hF'.le (F' (F' (n + 1)))
      omega) fun i j => by
        obtain ⟨p, q⟩ := hF.C (n := n + 1) (by omega) (a' i j)
        rw [charmatrix_apply]
        refine hF'.core_arithmetic_prop_lem_12 ?_ p
        rw [diagonal_apply]
        split_ifs
        · exact q
        · simpa using hF'.int (n := n + 1) 0 (by omega) (by simp)
    refine MatrixLinearNs466.mono (hR K _ A.charpoly x A.charpoly_monic.ne_zero m.1 m.2 ?_) (by omega)
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨y, sumDef_200, by simp [sub_mulVec, e]⟩

theorem submodule_iff_of_card_lem : ∃ Φ, CoreArithmeticNs158 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → K),
    Fintype.card ι ≤ n → (∀ k i, MatrixLinearNs466 n (A k i)) → ∃ y : Fin n → ι → K, (∀ j i, MatrixLinearNs466 (Φ n) (y j i)) ∧
      ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ x ∈ Submodule.span K (Set.range y) := by
  classical
  obtain ⟨F, cF, mF, hF⟩ := computable_mono_abs_exists_lem
  obtain ⟨D, cont_deriv_norm_eq_lem_4, hD⟩ := matrix_det_card_exists_lem_2
  have h_le_hyp_1420 := cont_deriv_norm_eq_lem_4.1
  obtain ⟨Φ, c, h⟩ := core_arithmetic_exists_of_computable_lem_2 (Φ := fun n => F (F (F (F (F (F (F (D (F (F n)))))))))) (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι κ _ A k a => ?_⟩
  replace hF := hF K
  rcases isEmpty_or_nonempty ι with z | z
  · exact ⟨0, fun _ i => z.elim i, fun x => iff_of_true (fun _ => by simp [dotProduct])
      (Subsingleton.elim 0 x ▸ zero_mem _)⟩
  obtain ⟨μ, s, -, sp, li⟩ := exists_linearIndependent' K A
  have := li.finite
  have := Fintype.ofFinite μ
  have m : Fintype.card μ ≤ n := by simpa using li.fintype_card_le_finrank.trans (by simpa using k)
  let B : Matrix μ ι K := Matrix.of (A ∘ s)
  have b : ∀ i j, MatrixLinearNs466 n (B i j) := fun i j => a _ _
  obtain ⟨S, b', u⟩ : ∃ S : Matrix ι μ K, (∀ i j, MatrixLinearNs466 n (S i j)) ∧ IsUnit (B * S).det := by
    obtain ⟨ν, t, -, submoduleDef_184, convexMeasureDef_126⟩ := exists_linearIndependent' K B.col
    have := convexMeasureDef_126.finite
    have := Fintype.ofFinite ν
    have e : Fintype.card μ = Fintype.card ν := by
      rw [← finrank_span_eq_card convexMeasureDef_126, submoduleDef_184, ← rank_eq_finrank_span_cols]
      exact (LinearIndependent.rank_matrix (M := B) li).symm
    let g := Fintype.equivOfCardEq e
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := Fintype.card_pos (α := ι); omega⟩
    refine ⟨Matrix.of fun i j => if i = t (g j) then 1 else 0, fun _ _ => matrix_linear_prop_lem_2588, ?_⟩
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert convexMeasureDef_126.comp g g.injective using 1
    ext j i
    simp [mul_apply]
  have ker : ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ B *ᵥ x = 0 := fun x =>
    ⟨fun e => funext fun i => e _, fun e k => by
      have : A k ∈ Submodule.span K (Set.range (A ∘ s)) := sp ▸ Submodule.subset_span ⟨k, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
      rw [← hc, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct, show (A ∘ s) i ⬝ᵥ x = 0 from congrFun e i, smul_zero]⟩
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using k)
  have sj := Function.invFun_surjective f.injective
  have l1 := hF.le n
  have sqrtNormIntegralDef := hF.le (F n)
  have core_arithmetic_le_lem_1308 := cont_deriv_norm_eq_lem_4.2.2 (F (F n))
  have core_arithmetic_le_lem_2090 := hF.le (D (F (F n)))
  have core_arithmetic_le_lem_6338 := hF.le (F (D (F (F n))))
  have core_arithmetic_le_lem_4034 := hF.le (F (F (D (F (F n)))))
  have core_arithmetic_le_lem_1406 := hF.le (F (F (F (D (F (F n))))))
  have core_arithmetic_le_lem_4728 := (hD K _ μ (B * S) (by omega) (matrix_linear_prop_of_matrix_card_lem hF k b b')).2.1
  have core_arithmetic_le_lem_2850 := matrix_linear_prop_of_matrix_card_lem hF (n := D (F (F n))) (by omega) core_arithmetic_le_lem_4728 fun i j => (b i j).mono (by omega)
  have core_arithmetic_le_lem_3670 := matrix_linear_prop_of_matrix_card_lem hF (by omega) (fun i j => (b' i j).mono (by omega)) core_arithmetic_le_lem_2850
  refine ⟨(1 - S * ((B * S)⁻¹ * B)).col ∘ Function.invFun f, fun j i => ?_,
    fun x => ?_⟩
  · refine MatrixLinearNs466.mono (hF.core_arithmetic_prop_lem_12 (MatrixLinearNs466.mono (m := 0 + 1) ?_ (by omega)) (core_arithmetic_le_lem_3670 _ _)) (h n n le_rfl)
    rw [one_apply]
    exact matrix_linear_prop_lem_2588
  · rw [ker, sj.range_comp, ← range_mulVecLin]
    constructor
    · intro e
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e,
        mulVec_zero, mulVec_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ u, sub_self, zero_mulVec]

theorem card_exists_lem_4 : ∃ Φ, CoreArithmeticNs158 Φ ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → 𝕜) (b : κ → 𝕜),
    Fintype.card ι ≤ n → (∀ k i, MatrixLinearNs466 n (A k i)) → (∀ k, MatrixLinearNs466 n (b k)) → (∃ x, ∀ k, A k ⬝ᵥ x = b k) →
      ∃ x, (∀ i, MatrixLinearNs466 (Φ n) (x i)) ∧ ∀ k, A k ⬝ᵥ x = b k := by
  obtain ⟨K, IsTensorLiouvilleLePred, hK⟩ := submodule_iff_of_card_lem
  obtain ⟨R, matrixDef_284, hR⟩ := artin_galois_exists_lem_700
  have h_eq_hyp_2224 := IsTensorLiouvilleLePred.1
  have h_eq_hyp_1060 := matrixDef_284.1
  obtain ⟨Φ, c, h⟩ := core_arithmetic_exists_of_computable_lem_2 (Φ := fun n => R (K (n + 1))) (by fun_prop)
  refine ⟨Φ, c, fun 𝕜 _ _ n ι κ _ A b k a a' ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := hK 𝕜 (n + 1) (Option ι) κ (fun k o => o.elim (-b k) (A k)) (by simpa using k)
    fun k o => by
      cases o
      exacts [(a' k).core_arithmetic_eq_lem_90.2.mono (by omega), (a k _).mono (by omega)]
  have m := (y2 fun o => o.elim 1 x).1 fun k => by
    simp [dotProduct, Fintype.sum_option, ← hx k]
  obtain ⟨j, hj⟩ : ∃ j, y j none ≠ 0 := by
    by_contra! z
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 m
    simpa [z] using congrFun ht none
  refine ⟨fun i => y j (some i) / y j none,
    fun i => (hR 𝕜 _ _ _ (core_arithmetic_le_lem_1694 j _) (core_arithmetic_le_lem_1694 j _)).2.2.2.1.mono (h n n le_rfl), fun k => ?_⟩
  have := (y2 (y j)).2 (Submodule.subset_span ⟨j, rfl⟩) k
  simp only [dotProduct, Fintype.sum_option, Option.elim] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hj]
  linear_combination this

end LinearRecurrenceNs142
