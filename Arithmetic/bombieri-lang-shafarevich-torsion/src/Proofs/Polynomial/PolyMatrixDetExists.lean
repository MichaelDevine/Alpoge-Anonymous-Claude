import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly7

namespace aux_sym_9224

open Matrix

theorem computable_exists_lem_3 : ∃ F, Computable F ∧ Monotone F ∧ ∀ (K : Type) [Field K] [CharZero K],
    X.aux_sym_6440 (fun n => {z : K | aux_sym_1601 n z}) F := by
  obtain ⟨Φ, c, h⟩ := aux_le_lem_7337
  obtain ⟨F, a, b, d⟩ := X.aux_lem_17194 c.1
  exact ⟨F, a, b, fun K _ _ => d K _ (fun k z a => aux_sym_1601.mono a k) (fun a k l => aux_lem_3017 k l)
    fun n a b p q => ⟨(h K n a b p q).1, (h K n a b p q).2.2.1⟩⟩

theorem poly_coeff_le_lem_51 : ∃ Φ, AuxNs307 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (P : Polynomial K) (z : K),
    P.natDegree ≤ n → (∀ i, aux_sym_1601 n (P.coeff i)) → aux_sym_1601 n z → aux_sym_1601 (Φ n) (P.eval z) := by
  obtain ⟨F, cF, -, hF⟩ := computable_exists_lem_3
  obtain ⟨Φ, c, h⟩ := le_of_computable_lem (Φ := fun n => F (F (F n))) (by fun_prop)
  exact ⟨Φ, c, fun K _ _ n P z d s k => aux_sym_1601.mono ((hF K).eval ⟨d, s⟩ k) (h n n le_rfl)⟩

theorem of_matrix_card_lem {K : Type} [Field K] {F : ℕ → ℕ} (h : X.aux_sym_6440 (fun n => {z : K | aux_sym_1601 n z}) F) {n : ℕ} {ι κ μ : Type} [Fintype κ]
    {A : Matrix ι κ K} {B : Matrix κ μ K} (c : Fintype.card κ ≤ n) (a : ∀ i j, aux_sym_1601 n (A i j))
    (b : ∀ i j, aux_sym_1601 n (B i j)) (i j) : aux_sym_1601 (F (F n)) ((A * B) i j) :=
  h.sum Finset.univ (c.trans (by have := h.le n; omega)) fun k _ => h.mul (a i k) (b k j)

theorem aux_lem_33392 {K : Type} [Field K] [CharZero K] {n : ℕ} {p : Prop} [Decidable p] :
    aux_sym_1601 (n + 1) (if p then 1 else 0 : K) := by
  split_ifs
  · simpa using aux_lem_11494 (K := K) (n := n + 1) (q := 1) (by simp) (by simp)
  · simpa using aux_lem_11494 (K := K) (n := n + 1) (q := 0) (by simp) (by simp)

theorem matrix_det_ne_zero_lem_28 : ∃ Φ, AuxNs307 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K),
    Fintype.card ι ≤ n → (∀ i j, aux_sym_1601 n (A i j)) → aux_sym_1601 (Φ n) A.det ∧ (∀ i j, aux_sym_1601 (Φ n) (A⁻¹ i j)) ∧
      ∀ (x : K) (y : ι → K), y ≠ 0 → A *ᵥ y = x • y → aux_sym_1601 (Φ n) x := by
  obtain ⟨F, cF, mF, hF⟩ := computable_exists_lem_3
  obtain ⟨F', h_step_46396, -, hF'⟩ := X.computable_exists_lem_4 cF
  obtain ⟨G, h_step_37178⟩ : ∃ G : ℕ → ℕ, G = fun n => F (F (F n) + n.factorial) := ⟨_, rfl⟩
  obtain ⟨G', h_step_44077⟩ : ∃ G : ℕ → ℕ, G = fun n => F' (F' (F' n) + n.factorial) := ⟨_, rfl⟩
  have cG : Computable G := by rw [h_step_37178]; fun_prop
  have h_step_37611 : Computable G' := by rw [h_step_44077]; fun_prop
  obtain ⟨R, aux_sym_2847, hR⟩ := poly_coeff_ne_zero_lem_9
  have h_step_6174 := aux_sym_2847.1
  obtain ⟨Φ, c, h⟩ := le_of_computable_lem (Φ := fun n => F (G (n + 1)) + R (G' (F' (F' (F' (n + 1))))))
    (by fun_prop)
  refine ⟨Φ, c, fun K _ _ n ι _ _ A k a => ?_⟩
  replace hF := hF K
  replace hF' := hF' K _ hF
  have hG (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K) (hc : Fintype.card κ ≤ n)
      (hM : ∀ i j, aux_sym_1601 n (M i j)) : aux_sym_1601 (G n) M.det := by
    rw [h_step_37178]; exact hF.det n κ M hc hM
  have hG' (n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (Polynomial K))
      (hc : Fintype.card κ ≤ n) (hM : ∀ i j, M i j ∈ X.aux_sym_7951 (fun n => {z : K | aux_sym_1601 n z}) n) :
      M.det ∈ X.aux_sym_7951 (fun n => {z : K | aux_sym_1601 n z}) (G' n) := by
    rw [h_step_44077]; exact hF'.det n κ M hc hM
  have l := h n n le_rfl
  have a' : ∀ i j, aux_sym_1601 (n + 1) (A i j) := fun i j => (a i j).mono (by omega)
  have d : aux_sym_1601 (G (n + 1)) A.det := hG _ ι A (by omega) a'
  refine ⟨aux_sym_1601.mono (hF.up d) (by omega), fun i j => ?_, fun x y aux_sym_3129 e => ?_⟩
  · rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
    refine aux_sym_1601.mono (hF.mul d.aux_decl_130.1 (hG _ ι _ (by omega) fun s t => ?_)) (by omega)
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; exact aux_lem_33392
    · exact a' s t
  · have m := hG' (F' (F' (F' (n + 1)))) ι (charmatrix A) (by
      have := hF'.le (n + 1)
      have := hF'.le (F' (n + 1))
      have := hF'.le (F' (F' (n + 1)))
      omega) fun i j => by
        obtain ⟨p, q⟩ := hF.C (n := n + 1) (by omega) (a' i j)
        rw [charmatrix_apply]
        refine hF'.aux_sym_60 ?_ p
        rw [diagonal_apply]
        split_ifs
        · exact q
        · simpa using hF'.int (n := n + 1) 0 (by omega) (by simp)
    refine aux_sym_1601.mono (hR K _ A.charpoly x A.charpoly_monic.ne_zero m.1 m.2 ?_) (by omega)
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    exact ⟨y, aux_sym_3129, by simp [sub_mulVec, e]⟩

theorem submodule_card_iff_lem : ∃ Φ, AuxNs307 Φ ∧ ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → K),
    Fintype.card ι ≤ n → (∀ k i, aux_sym_1601 n (A k i)) → ∃ y : Fin n → ι → K, (∀ j i, aux_sym_1601 (Φ n) (y j i)) ∧
      ∀ x, (∀ k, A k ⬝ᵥ x = 0) ↔ x ∈ Submodule.span K (Set.range y) := by
  classical
  obtain ⟨F, cF, mF, hF⟩ := computable_exists_lem_3
  obtain ⟨D, aux_sym_10316, hD⟩ := matrix_det_ne_zero_lem_28
  have h_step_5217 := aux_sym_10316.1
  obtain ⟨Φ, c, h⟩ := le_of_computable_lem (Φ := fun n => F (F (F (F (F (F (F (D (F (F n)))))))))) (by fun_prop)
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
  have b : ∀ i j, aux_sym_1601 n (B i j) := fun i j => a _ _
  obtain ⟨S, b', u⟩ : ∃ S : Matrix ι μ K, (∀ i j, aux_sym_1601 n (S i j)) ∧ IsUnit (B * S).det := by
    obtain ⟨ν, t, -, aux_sym_5862, aux_sym_1530⟩ := exists_linearIndependent' K B.col
    have := aux_sym_1530.finite
    have := Fintype.ofFinite ν
    have e : Fintype.card μ = Fintype.card ν := by
      rw [← finrank_span_eq_card aux_sym_1530, aux_sym_5862, ← rank_eq_finrank_span_cols]
      exact (LinearIndependent.rank_matrix (M := B) li).symm
    let g := Fintype.equivOfCardEq e
    obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := Fintype.card_pos (α := ι); omega⟩
    refine ⟨Matrix.of fun i j => if i = t (g j) then 1 else 0, fun _ _ => aux_lem_33392, ?_⟩
    rw [← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert aux_sym_1530.comp g g.injective using 1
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
  have aux_sym_1247 := hF.le (F n)
  have aux_sym_2187 := aux_sym_10316.2.2 (F (F n))
  have aux_sym_3490 := hF.le (D (F (F n)))
  have aux_sym_10256 := hF.le (F (D (F (F n))))
  have aux_sym_6523 := hF.le (F (F (D (F (F n)))))
  have aux_sym_2344 := hF.le (F (F (F (D (F (F n))))))
  have aux_sym_7635 := (hD K _ μ (B * S) (by omega) (of_matrix_card_lem hF k b b')).2.1
  have aux_sym_4725 := of_matrix_card_lem hF (n := D (F (F n))) (by omega) aux_sym_7635 fun i j => (b i j).mono (by omega)
  have aux_sym_5959 := of_matrix_card_lem hF (by omega) (fun i j => (b' i j).mono (by omega)) aux_sym_4725
  refine ⟨(1 - S * ((B * S)⁻¹ * B)).col ∘ Function.invFun f, fun j i => ?_,
    fun x => ?_⟩
  · refine aux_sym_1601.mono (hF.aux_sym_60 (aux_sym_1601.mono (m := 0 + 1) ?_ (by omega)) (aux_sym_5959 _ _)) (h n n le_rfl)
    rw [one_apply]
    exact aux_lem_33392
  · rw [ker, sj.range_comp, ← range_mulVecLin]
    constructor
    · intro e
      exact ⟨x, by rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e,
        mulVec_zero, mulVec_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        mul_nonsing_inv_cancel_left _ _ u, sub_self, zero_mulVec]

theorem card_le_lem_7 : ∃ Φ, AuxNs307 Φ ∧ ∀ (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] (n : ℕ) (ι κ : Type) [Fintype ι]
    (A : κ → ι → 𝕜) (b : κ → 𝕜),
    Fintype.card ι ≤ n → (∀ k i, aux_sym_1601 n (A k i)) → (∀ k, aux_sym_1601 n (b k)) → (∃ x, ∀ k, A k ⬝ᵥ x = b k) →
      ∃ x, (∀ i, aux_sym_1601 (Φ n) (x i)) ∧ ∀ k, A k ⬝ᵥ x = b k := by
  obtain ⟨K, aux_sym_1123, hK⟩ := submodule_card_iff_lem
  obtain ⟨R, aux_sym_2847, hR⟩ := aux_le_lem_7337
  have h_step_12840 := aux_sym_1123.1
  have h_step_6174 := aux_sym_2847.1
  obtain ⟨Φ, c, h⟩ := le_of_computable_lem (Φ := fun n => R (K (n + 1))) (by fun_prop)
  refine ⟨Φ, c, fun 𝕜 _ _ n ι κ _ A b k a a' ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := hK 𝕜 (n + 1) (Option ι) κ (fun k o => o.elim (-b k) (A k)) (by simpa using k)
    fun k o => by
      cases o
      exacts [(a' k).aux_decl_130.2.mono (by omega), (a k _).mono (by omega)]
  have m := (y2 fun o => o.elim 1 x).1 fun k => by
    simp [dotProduct, Fintype.sum_option, ← hx k]
  obtain ⟨j, hj⟩ : ∃ j, y j none ≠ 0 := by
    by_contra! z
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 m
    simpa [z] using congrFun ht none
  refine ⟨fun i => y j (some i) / y j none,
    fun i => (hR 𝕜 _ _ _ (aux_sym_2778 j _) (aux_sym_2778 j _)).2.2.2.1.mono (h n n le_rfl), fun k => ?_⟩
  have := (y2 (y j)).2 (Submodule.subset_span ⟨j, rfl⟩) k
  simp only [dotProduct, Fintype.sum_option, Option.elim] at this
  simp only [dotProduct, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_iff hj]
  linear_combination this

end aux_sym_9224
