import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def aux_sym_344 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def AuxNs111 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (aux_sym_344 v M i) - Real.log (v M.det)

noncomputable def aux_sym_5702 (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def aux_sym_2745 (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma aux_eq_lem_11912 {v : AbsoluteValue L ℝ} (aux_sym_6589 : IsNonarchimedean ⇑v) (n : ℕ) :
    aux_sym_2745 v n = 1 := by
  simp [aux_sym_2745, aux_sym_6589]

lemma aux_eq_lem_5246 {v : AbsoluteValue L ℝ} (aux_sym_6589 : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    aux_sym_2745 v n = n := by
  simp [aux_sym_2745, aux_sym_6589]

lemma aux_le_lem_2543 (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ aux_sym_2745 v n := by
  by_cases aux_sym_6589 : IsNonarchimedean ⇑v
  · rw [aux_eq_lem_11912 aux_sym_6589]
  · rw [aux_eq_lem_5246 aux_sym_6589]
    exact_mod_cast hn

lemma aux_eq_lem_1320 (v : AbsoluteValue L ℝ) (r : ℕ) : aux_sym_5702 v r = aux_sym_2745 v r.factorial * aux_sym_2745 v r ^ r := by
  by_cases aux_sym_6589 : IsNonarchimedean ⇑v
  · simp [aux_sym_5702, aux_sym_2745, aux_sym_6589]
  · simp [aux_sym_5702, aux_sym_2745, aux_sym_6589]

lemma aux_lt_lem_895 (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < aux_sym_5702 v r := by
  rw [aux_eq_lem_1320]
  have h1 := aux_le_lem_2543 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := aux_le_lem_2543 v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma aux_le_lem_6822 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ aux_sym_344 v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma aux_le_lem_9233 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ aux_sym_344 v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma lt_of_matrix_det_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < aux_sym_344 v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (aux_le_lem_9233 v M i l))

lemma sum_le_of_finset_lem_107 {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ aux_sym_2745 v s.card * B := by
  by_cases aux_sym_6589 : IsNonarchimedean ⇑v
  · rw [aux_eq_lem_11912 aux_sym_6589, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup aux_sym_6589 hs).trans (Finset.sup'_le hs _ h)
  · rw [aux_eq_lem_5246 aux_sym_6589]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma det_le_of_matrix_lem {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ aux_sym_2745 v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := sum_le_of_finset_lem_107 v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma det_ne_zero_lem_39 {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have h_step_26873 : Submodule.span L (Set.range u) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨φ, hφ, aux_sym_5060⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr aux_sym_8036) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [aux_sym_5060] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, aux_sym_2720, h_step_26873, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have h_step_21558 : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h_step_21558
  exact h_step_21558.ne_zero

end X

variable {L : Type} [Field L]

theorem aux_sym_8729 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨aux_sym_6713, hg0, h_step_5008⟩ := X.det_ne_zero_lem_39 (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨aux_sym_6713, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos h_step_5008) (he0 ⟨aux_sym_6713, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with h_step_53407
  set X := S * A⁻¹ with h_step_47152
  have h_step_27813 : X * A = S := by
    rw [h_step_47152, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have aux_sym_10077 : S l = ∑ b, X l b • A b := by
    funext k
    rw [← h_step_27813]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h_step_28212 : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [aux_sym_10077, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [h_step_53407, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, aux_sym_8036⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq aux_sym_8036 (by funext k; simp [hii])]
      simp
  rw [h_step_28212, map_mul] at hle
  have h_step_3190 : 0 < v A.det := v.pos hA
  by_contra hgt
  have h_step_33970 := lt_of_not_ge hgt
  nlinarith

namespace X

lemma aux_sym_8482 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (aux_sym_9572 : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (h_step_35270 : M' * S = diagonal la' * M' * T)
    (h_step_43481 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      aux_sym_5702 v (Fintype.card ι) * a' * (∏ i, aux_sym_344 v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have h_step_13962 : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have h_step_8087 : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have h_step_12822 : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have h_step_11054 : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have h_step_26231 : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, h_step_13962, h_step_12822]
      · have aux_sym_8036 : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, h_step_13962, aux_sym_8036]
      · simp [P, h_step_8087]
      · simp [P, E, h_step_8087, h_step_11054, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [h_step_26231, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let aux_sym_3759 : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have h_step_24403 : M' * P = aux_sym_3759 * B := by
    simp only [P, aux_sym_3759, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, h_step_35270]
    simp [Matrix.mul_assoc]
  have aux_sym_6395 : M'.det * (S.submatrix g id).det = (aux_sym_3759.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (aux_sym_3759 * B).submatrix id e.symm =
        aux_sym_3759.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul aux_sym_3759 B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, h_step_24403, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (aux_sym_3759.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * aux_sym_2745 v (Fintype.card ι) else 1) * aux_sym_344 v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have aux_sym_1515 : aux_sym_3759.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [aux_sym_3759, h_step_12822, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [aux_sym_1515, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := sum_le_of_finset_lem_107 v Finset.univ (fun l => M' i l * T1 l b) (aux_sym_344 v M' i)
        (aux_le_lem_6822 v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ aux_sym_344 v M' i * 1 :=
                mul_le_mul (aux_le_lem_9233 v M' i l) (aux_sym_9572 l b) (v.nonneg _) (aux_le_lem_6822 v M' i)
            _ = aux_sym_344 v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have aux_sym_1515 : aux_sym_3759.submatrix id e.symm i c = M' i c := by
        have h' := h_step_11054 ⟨c, hc⟩
        simp [aux_sym_3759, E, h', Matrix.mul_apply]
      rw [aux_sym_1515]
      exact aux_le_lem_9233 v M' i c
  have h_step_17777 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have aux_sym_5060 : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [aux_sym_5060, Finset.card_map, Finset.card_map, Finset.card_univ]
  have h_step_51665 : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (h_step_43481 _ (h_step_17777 1))
  have hc1 := aux_le_lem_2543 v hι
  have h_step_3293 : 0 ≤ ∏ i, aux_sym_344 v M' i := Finset.prod_nonneg fun i _ => aux_le_lem_6822 v M' i
  have h_step_23397 : 0 ≤ aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have aux_sym_8200 : ∀ σ : Equiv.Perm ι, ∏ i, v (aux_sym_3759.submatrix id e.symm i (σ i)) ≤
      a' * aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, aux_sym_344 v M' i := by
    intro σ
    calc ∏ i, v (aux_sym_3759.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * aux_sym_2745 v (Fintype.card ι) else 1) *
            aux_sym_344 v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, aux_sym_344 v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, h_step_17777 σ]
      _ ≤ a' * aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, aux_sym_344 v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h_step_43481 _ (h_step_17777 σ)) h_step_23397) h_step_3293
  have hB0 : 0 ≤ a' * aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, aux_sym_344 v M' i :=
    mul_nonneg (mul_nonneg h_step_51665 h_step_23397) h_step_3293
  have h_step_15926 := det_le_of_matrix_lem v (aux_sym_3759.submatrix id e.symm) _ hB0 aux_sym_8200
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have aux_sym_5406 : aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ ≤
      aux_sym_2745 v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := aux_le_lem_2543 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (aux_sym_3759.submatrix id e.symm).det ≤ aux_sym_5702 v (Fintype.card ι) * a' * ∏ i, aux_sym_344 v M' i := by
    rw [aux_eq_lem_1320]
    calc v (aux_sym_3759.submatrix id e.symm).det
        ≤ aux_sym_2745 v (Fintype.card ι).factorial *
            (a' * aux_sym_2745 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, aux_sym_344 v M' i) := h_step_15926
      _ ≤ aux_sym_2745 v (Fintype.card ι).factorial *
            (a' * aux_sym_2745 v (Fintype.card ι) ^ Fintype.card ι * ∏ i, aux_sym_344 v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_5406 h_step_51665) h_step_3293
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (aux_sym_3759.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, aux_sym_6395]
    _ ≤ aux_sym_5702 v (Fintype.card ι) * a' * (∏ i, aux_sym_344 v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem aux_sym_5471 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (aux_sym_3059 : M * S = diagonal la * M * T)
    (h_step_35270 : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (h_step_43481 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.AuxNs111 v M + X.AuxNs111 v M' + 2 * Real.log (X.aux_sym_5702 v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := aux_sym_8729 v S hS
  obtain ⟨g', hg', hA', aux_sym_9572⟩ := aux_sym_8729 v T hT
  have h_step_13970 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk h_step_13970
  have h_step_26927 : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have h_step_54640 : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have h_step_16797 : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, aux_sym_5952, h_step_21458⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have h_step_1603 : i ∉ J := fun h => by simpa using aux_sym_5952 h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem h_step_1603, h_step_21458]; omega
    have h := hla _ hc
    rw [Finset.prod_insert h_step_1603, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.aux_sym_8482 v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    aux_sym_9572 h_step_54640 h_step_35270 h_step_43481
  have h_step_26114 : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [h_step_16797 i]
    rw [Matrix.mul_assoc, aux_sym_3059, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have h_step_40056 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.aux_sym_8482 v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 h_step_26927 h_step_26114 h_step_40056
  have h_step_3190 := v.pos hA
  have h_step_43730 := v.pos hA'
  have h_step_12914 := v.pos hM
  have h_step_6375 := v.pos hM'
  have hP : 0 < ∏ i, X.aux_sym_344 v M i := Finset.prod_pos fun i _ => X.lt_of_matrix_det_lem_2 v M hM i
  have hP' : 0 < ∏ i, X.aux_sym_344 v M' i :=
    Finset.prod_pos fun i _ => X.lt_of_matrix_det_lem_2 v M' hM' i
  have hka := X.aux_lt_lem_895 v hι
  have hK2 : 0 < X.aux_sym_5702 v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have h_step_8187 : 0 < X.aux_sym_5702 v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have h_step_21208 : 0 < X.aux_sym_5702 v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.aux_sym_344 v M i := mul_pos h_step_8187 hP
  have hQ : 0 < X.aux_sym_5702 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.aux_sym_344 v M i) * ∏ i, X.aux_sym_344 v M' i :=
    mul_pos h_step_21208 hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.aux_sym_5702 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.aux_sym_344 v M i) * ∏ i, X.aux_sym_344 v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have aux_sym_4295 := le_of_mul_le_mul_right key (mul_pos h_step_3190 h_step_43730)
  have hlhs : 0 < v M.det * v M'.det := mul_pos h_step_12914 h_step_6375
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have aux_sym_5417 := Real.log_le_log hlhs aux_sym_4295
  rw [Real.log_mul h_step_12914.ne' h_step_6375.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul h_step_21208.ne' hP'.ne',
    Real.log_mul h_step_8187.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.lt_of_matrix_det_lem_2 v M hM i).ne'),
    Real.log_prod (fun i _ => (X.lt_of_matrix_det_lem_2 v M' hM' i).ne')] at aux_sym_5417
  unfold X.AuxNs111
  push_cast at aux_sym_5417
  linarith

end AuxNs604
