import Proofs.Finset.NnrealFinsetCardLe16

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section DistNnrealNs4
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
private theorem aux_le_lem_4725 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |aux_decl_156 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (min_le_left _ _).trans_lt x.2.isLt
  unfold aux_decl_156
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm) hκ
  · simp

private theorem sum_le_lem_118 (S : AuxNs2854 d n) (v : σ × Fin n → ℝ) :
    AuxNs6801.sumDef_16 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  calc AuxNs6801.sumDef_16 S v v = ∑ x, ∑ y, v x * aux_decl_156 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        gcongr with x _ y _
        calc v x * aux_decl_156 σ n S.κ x y * v y ≤ |v x| * |aux_decl_156 σ n S.κ x y| * |v y| := by
              rw [← abs_mul, ← abs_mul]; exact le_abs_self _
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| := by
              gcongr; exact aux_le_lem_4725 S.fld_2906 x y
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        simp_rw [Finset.mul_sum, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring

private theorem le_of_nnreal_sum_lem (S : AuxNs2854 d n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : AuxNs6801.nnrealDef_119 S a b ≤ c := by
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 := by
    gcongr with α; exact hB α
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg n.cast_nonneg S.fld_2906
  rw [AuxNs6801.nnrealDef_119, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt ((sum_le_lem_118 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))

end DistNnrealNs4

section Weights
variable {n : ℕ}

private theorem sum_le_lem_151 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  exact mul_le_of_le_one_left hc (by exact_mod_cast h1)

private theorem sum_le_lem_128 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) := by gcongr with j; exact hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact sum_le_lem_151 hc o

private theorem aux_le_lem_9110 (o i : ℕ) (j : Fin n) :
    (nnrealDef_150 o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold nnrealDef_150
  split_ifs <;> simp

private theorem sum_le_lem_142 (o i : ℕ) : ∑ j : Fin n, (nnrealDef_150 o i j : ℝ) ≤ i + n :=
  sum_le_lem_128 i.cast_nonneg o _ (aux_le_lem_9110 o i)

end Weights

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem card_sum_eq_lem {β : Type} [Fintype β] (M : ℝ) :
    ∑ x : β × Bool, (if x.2 then M else 0) ^ 2 = Fintype.card β * M ^ 2 := by
  simp [Fintype.sum_prod_type]

private theorem aux_le_lem_2937 (h : K.AuxNs6394) :
    (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h1 := h.aux_le_lem_5181 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h1
  linarith [h.aux_le_lem_5674]

omit [Fintype ι] [DecidableEq ι] in
private theorem le_of_nnreal_lem_183 {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : aux_sym_788 dep)
    (b : Bool) (j : Fin n) :
    (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then 1 else 0 := by
  unfold G.wt
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem aux_le_lem_2548 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) :
    AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) (nnrealDef_167 K dep τ) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482 := by
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_fld_6
  refine le_of_nnreal_sum_lem K.level _ _
    (Sum.elim (fun _ => 0) fun x : AuxStruct196 dep => if x.2 then 0 else (n : ℝ)) ?_
    (by have := h.aux_lt_lem_508; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [nnrealDef_115, nnrealDef_167]
    · calc ∑ j, |(nnrealDef_115 K dep τ (.inr (β, false), j) : ℝ) -
              nnrealDef_167 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) := by
              gcongr with j
              simpa [nnrealDef_115, nnrealDef_167] using aux_le_lem_9110 (n := n) (G.aux_sym_788.aux_decl_404 β) 0 j
        _ = _ := by simp
    · simp [nnrealDef_115, nnrealDef_167]
  · have hsum : ∑ α : auxDef_689 K dep,
        (Sum.elim (fun _ => (0 : ℝ)) (fun x : AuxStruct196 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (aux_sym_788 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [hsum]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.auxDef_482 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (aux_sym_788 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.auxDef_482 ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) := by
          refine mul_le_mul h.aux_le_lem_2998 ?_ (by positivity) (by positivity)
          have := h.aux_le_lem_6011
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482) ^ 2 := by nlinarith [h4]

theorem aux_le_lem_4388 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) :
    K.auxDef_12364 * AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 *
        K.auxDef_482 * K.J / 2 := by
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_fld_6
  have hM := aux_le_lem_2937 h
  have aux_sym_1386 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [h.aux_le_lem_4665 13]
  have hgd : AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.auxDef_482
      / 2 := by
    refine le_of_nnreal_sum_lem K.level _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
      (by have := h.aux_lt_lem_508; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
        calc ∑ j, |(nnrealDef_115 K dep τ (.inl (β, i), j) : ℝ) - (0 : ℝ≥0)|
              ≤ ∑ j : Fin n, (nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) ((i : ℕ) + 1) j : ℝ) := by
                gcongr with j
                rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [nnrealDef_115, nnrealDef_134]
                split_ifs <;> simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := sum_le_lem_142 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [h.aux_le_lem_6011]
      · simp [nnrealDef_115]
    · have hsum : ∑ α : auxDef_689 K dep,
          (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) (fun _ : AuxStruct196 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod]
      rw [hsum]
      have h_step_22870 : 0 ≤ (K.Q : ℝ) ^ 41 * K.auxDef_482 ^ 2 := by positivity
      calc n * K.level.κ * (Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.auxDef_482 ^ 2) *
              (K.Q * (2 * (K.Q : ℝ) ^ 13) * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
            refine mul_le_mul h.aux_le_lem_2998 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((K.Q : ℝ) ^ 21 * K.auxDef_482 / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 h.aux_le_lem_8344) h_step_22870]
  calc K.auxDef_12364 * AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) 0
      ≤ K.auxDef_12364 * ((K.Q : ℝ) ^ 21 * K.auxDef_482 / 2) := by
        gcongr; exact h.aux_lt_lem_59.le
    _ = (K.Q : ℝ) ^ 13 * K.auxDef_12364 * ((K.Q : ℝ) ^ 8 * K.auxDef_482 / 2) := by ring
    _ = _ := by rw [h.aux_eq_lem_8302]; ring

theorem le_of_nnreal_lem_30 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (ω : ι → ℝ≥0) :
    AuxNs6801.nnrealDef_119 K.level (nnrealDef_117 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 *
        K.auxDef_482 := by
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_fld_6
  have hM := aux_le_lem_2937 h
  refine le_of_nnreal_sum_lem K.level _ _ (fun x : AuxStruct196 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0)
    ?_ (by have := h.aux_lt_lem_508; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [nnrealDef_117]
    · have hr : (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (aux_le_lem_6698 hs (G.aux_sym_788.aux_sym_73 β)).2.1
      calc ∑ j, |(nnrealDef_117 K dep τ ω ((β, true), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) j : ℝ) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [nnrealDef_117]
              split_ifs <;> simp
        _ ≤ (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℝ) + n := sum_le_lem_142 _ _
        _ ≤ _ := by simp only [↓reduceIte]; linarith [h.aux_le_lem_6011]
  · rw [card_sum_eq_lem]
    have h_step_45654 : 0 ≤ (K.Q : ℝ) ^ 28 * K.auxDef_482 ^ 2 := by positivity
    calc n * K.level.κ * (Fintype.card (aux_sym_788 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.auxDef_482 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2) := by
          refine mul_le_mul h.aux_le_lem_2998 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.auxDef_482) ^ 2 := by nlinarith [h_step_45654]

theorem nnreal_le_lem_7 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    AuxNs6801.nnrealDef_119 K.level (nnrealDef_117 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0
        fun β => ω (G.aux_sym_788.aux_sym_73 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482 := by
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_fld_6
  refine le_of_nnreal_sum_lem K.level _ _ (fun x : AuxStruct196 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := h.aux_lt_lem_508; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [nnrealDef_117, G.wt]
    · refine sum_le_lem_128 (by norm_num) (G.aux_sym_788.aux_decl_404 β) _ fun j => ?_
      simp only [nnrealDef_117, G.wt, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
      by_cases hτ : ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β)
      · obtain ⟨-, -, h1, h2⟩ := aux_le_lem_6698 hs (G.aux_sym_788.aux_sym_73 β)
        by_cases hj : (j : ℕ) = G.aux_sym_788.aux_decl_404 β
        · simp only [hτ, hj, nnrealDef_150, ↓reduceIte]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, nnrealDef_150, ↓reduceIte, mul_zero]
          split_ifs <;> simp
      · simp only [hτ, ↓reduceIte]
        rw [(hω _).resolve_left hτ]
        split_ifs <;> norm_num
  · rw [card_sum_eq_lem]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.auxDef_482 ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [h.aux_le_lem_6011, h.aux_le_lem_8344]
    calc n * K.level.κ * (Fintype.card (aux_sym_788 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.auxDef_482 ^ 2) * (K.Q * (11 / 10 * (K.Q : ℝ)) ^ 2) := by
          refine mul_le_mul h.aux_le_lem_2998 ?_ (by positivity) (by positivity)
          gcongr
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482) ^ 2 := by nlinarith [h4]

theorem nnreal_sum_le_lem_2 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    AuxNs6801.nnrealDef_119 K.level ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.auxDef_482)
        ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hc : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ K.Q := by exact_mod_cast hs.card_fld_6
  have hcard : ∑ _x : AuxStruct196 dep, (1 : ℝ) = 2 * Fintype.card (aux_sym_788 dep) := by
    simp [Fintype.card_prod]
    ring
  constructor
  · refine le_of_nnreal_sum_lem K.level _ _ (fun _ : AuxStruct196 dep => (N : ℝ)) ?_
      (by have := h.aux_lt_lem_508; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : ℝ≥0)|
            ≤ ∑ j : Fin n, (N : ℝ) * (if (j : ℕ) = G.aux_sym_788.aux_decl_404 β then 1 else 0) := by
              gcongr with j
              rw [NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply, smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              gcongr
              exact le_of_nnreal_lem_183 hst β b j
        _ ≤ N := by simpa using sum_le_lem_151 (n := n) N.cast_nonneg (G.aux_sym_788.aux_decl_404 β)
    · have hsum : ∑ _x : AuxStruct196 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (aux_sym_788 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hsum]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.auxDef_482 ^ 2 := by positivity
      calc n * K.level.κ * (2 * Fintype.card (aux_sym_788 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.auxDef_482 ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) := by
            refine mul_le_mul h.aux_le_lem_2998 ?_ (by positivity) (by positivity)
            gcongr
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.auxDef_482)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ)
          = ∑ α : AuxStruct196 dep, ∑ j : Fin n, (G.wt dep s t (α, j) : ℝ) := Fintype.sum_prod_type _
      _ ≤ ∑ _α : AuxStruct196 dep, (1 : ℝ) := by
          gcongr with α
          exact (Finset.sum_le_sum fun j _ => le_of_nnreal_lem_183 hst α.1 α.2 j).trans
            (sum_le_lem_151 zero_le_one _)
      _ = 2 * Fintype.card (aux_sym_788 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end aux_sym_4781.AuxStruct286
