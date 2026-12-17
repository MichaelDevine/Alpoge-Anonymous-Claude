module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

private theorem aux_le_lem_1159 (j : ℕ) : 0 ≤ E.expDef_32 j := by
  unfold expDef_32
  have := E.g.fld_2271
  positivity

private theorem aux_le_lem_7484 (j : ℕ) : E.g.β ≤ E.expDef_32 j := by
  unfold expDef_32
  have hb := E.g.fld_2271
  have hη := E.g.fld_2681
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem aux_le_lem_7856 {i j : ℕ} (h : i ≤ j) : E.expDef_32 i ≤ E.expDef_32 j := by
  unfold expDef_32
  have hb := E.g.fld_2271
  have hη := E.g.fld_2681
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem aux_le_lem_2098 : (5 : ℝ) ≤ E.P := by
  have := E.aux_sym_10850
  exact_mod_cast this

private theorem aux_eq_lem_3821 (j : ℕ) : E.expDef_32 (j + E.m₁) = E.P * E.expDef_32 j := by
  unfold expDef_32
  have hP : (0 : ℝ) < E.P := by linarith [aux_le_lem_2098 E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.aux_sym_5647, Real.exp_log hP]
  ring

private theorem lt_of_alg_hom_lem_18 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) :
    V.2 < E.aux_sym_7328 ∧ E.aux_sym_7328 - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.aux_sym_7328 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.fld_423
  have h1 := Nat.div_add_mod (E.aux_sym_7328 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.aux_sym_7328 - 1 - x.2) hm
  simp only [auxDef_12773]
  rw [mul_comm] at h1
  generalize (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem le_of_alg_hom_lem_30 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.aux_sym_1039 V) : k * E.m₁ ≤ V.2 := by
  unfold aux_sym_1039 at hk
  exact (Nat.le_div_iff_mul_le E.fld_423).1 (by omega)

private theorem eq_of_alg_hom_lem_135 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k : ℕ}
    (hk : k < E.aux_sym_1039 V) : E.auxDef_2186 (E.auxDef_11666 V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := lt_of_alg_hom_lem_18 E hV
  have aux_sym_9143 := le_of_alg_hom_lem_30 E hk
  have hm : 0 < E.m₁ := E.fld_423
  simp only [auxDef_2186, auxDef_11666]
  have e : E.aux_sym_7328 - 1 - (V.2 - k * E.m₁) = (E.aux_sym_7328 - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at aux_sym_9143 ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem aux_le_lem_5830 (f : ℕ → ℕ) {h j : ℕ} (hj : j < aux_sym_141.aux_sym_239.aux_sym_7782 f h) :
    ∃ i < h, aux_sym_141.aux_sym_239.aux_sym_7782 f i ≤ j ∧ j < aux_sym_141.aux_sym_239.aux_sym_7782 f (i + 1) := by
  induction h with
  | zero => simp [aux_sym_141.aux_sym_239.aux_sym_7782] at hj
  | succ h ih =>
    by_cases hlt : j < aux_sym_141.aux_sym_239.aux_sym_7782 f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem le_of_alg_hom_lem_83 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.expDef_32 (E.auxDef_11666 V k).2 / E.P ≤ E.algHomDef_72 f V k ∧
      E.algHomDef_72 f V k ≤ E.expDef_32 (E.auxDef_11666 V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [aux_le_lem_2098 E]
  have h0 := aux_le_lem_1159 E (E.auxDef_11666 V k).2
  have hd : E.expDef_32 (E.auxDef_11666 V k).2 / E.P ≤ E.expDef_32 (E.auxDef_11666 V k).2 := div_le_self h0 hP
  unfold algHomDef_72
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem lt_of_alg_hom_lem_13 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k : ℕ} (hk : k < E.aux_sym_1039 V) :
    E.auxDef_12773 (E.auxDef_11666 V k) = V ∧ (E.auxDef_11666 V k).2 < E.aux_sym_7328 := by
  obtain ⟨hV2, -⟩ := lt_of_alg_hom_lem_18 E hV
  have aux_sym_9143 := le_of_alg_hom_lem_30 E hk
  have hn := eq_of_alg_hom_lem_135 E hV hk
  refine ⟨?_, ?_⟩
  · change (E.aux_sym_2504⁻¹ ^ E.auxDef_2186 (E.auxDef_11666 V k).2 * (E.auxDef_11666 V k).1,
      (E.auxDef_11666 V k).2 + E.auxDef_2186 (E.auxDef_11666 V k).2 * E.m₁) = V
    rw [hn]
    simp only [auxDef_11666]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel aux_sym_9143
  · simp only [auxDef_11666]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem lt_of_alg_hom_lem_10 (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.aux_sym_7328) :
    E.auxDef_11666 (E.auxDef_12773 x) (E.auxDef_2186 x.2) = x ∧ E.auxDef_2186 x.2 < E.aux_sym_1039 (E.auxDef_12773 x) := by
  have hm : 0 < E.m₁ := E.fld_423
  refine ⟨?_, ?_⟩
  · simp only [auxDef_11666, auxDef_12773, auxDef_2186]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [aux_sym_1039, auxDef_12773, auxDef_2186]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.aux_sym_7328 - 1 - x.2) / E.m₁ = B
    omega

theorem eq_of_alg_hom_lem_66 (f : AuxNs2220 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) :
    aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) = E.algHomFinsetSumDef_4 f V := by
  unfold aux_sym_141.aux_sym_239.aux_sym_7782 algHomFinsetSumDef_4
  refine Finset.sum_nbij' (E.auxDef_11666 V) (fun x => E.auxDef_2186 x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.aux_sym_1039 V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := lt_of_alg_hom_lem_13 E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (lt_of_alg_hom_lem_10 E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact eq_of_alg_hom_lem_135 E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (lt_of_alg_hom_lem_10 E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [aux_sym_6684, if_pos (Finset.mem_range.1 hk)]

theorem le_of_alg_hom_lem_80 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.algHomDef_72 f V k := by
  exact le_trans (div_nonneg (aux_le_lem_1159 E _) (Nat.cast_nonneg _)) (le_of_alg_hom_lem_83 E f V k).1

theorem le_of_alg_hom_lem_89 (f : AuxNs2220 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k k' : ℕ} (h_step_3248 : k ≤ k')
    (hk' : k' < E.aux_sym_1039 V) : E.algHomDef_72 f V k' ≤ E.algHomDef_72 f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [aux_le_lem_2098 E]
  have hkm' := le_of_alg_hom_lem_30 E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ h_step_3248
  have hle : E.expDef_32 (E.auxDef_11666 V k').2 ≤ E.expDef_32 (E.auxDef_11666 V k).2 :=
    aux_le_lem_7856 E (Nat.sub_le_sub_left hkk' _)
  unfold algHomDef_72
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' h_step_3248)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le h_step_3248 with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have aux_sym_6640 : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at aux_sym_6640
    simp only [auxDef_11666]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at aux_sym_6640 hkk' ⊢
      generalize k' * E.m₁ = M' at aux_sym_6640 hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at aux_sym_6640 hkk' ⊢
      generalize k' * E.m₁ = M' at aux_sym_6640 hkk' hkm' ⊢
      omega
    rw [e1, aux_eq_lem_3821, le_div_iff₀ hP]
    have := aux_le_lem_7856 E e2
    nlinarith
  · exact hle

theorem eq_zero_of_alg_hom_lem_38 (f : AuxNs2220 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {j : ℕ}
    (hj : E.algHomFinsetSumDef_4 f V ≤ j) : E.algHomDef_215 f V j = 0 := by
  unfold algHomDef_215
  apply aux_sym_141.aux_sym_239.aux_eq_zero_lem_866
  rw [eq_of_alg_hom_lem_66 E f hV]
  exact hj

theorem le_of_alg_hom_lem_59 (f : AuxNs2220 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) :
    Antitone (E.algHomDef_215 f V) ∧ ∀ j, 0 ≤ E.algHomDef_215 f V j := by
  have hμ : ∀ i < E.aux_sym_1039 V, 0 ≤ E.algHomDef_72 f V i := fun i _ => le_of_alg_hom_lem_80 E f V i
  exact ⟨aux_sym_141.aux_sym_239.aux_lem_22539 hμ, fun j => aux_sym_141.aux_sym_239.aux_le_lem_2416 hμ j⟩

theorem eq_zero_of_alg_hom_lem_26 (f : AuxNs2220 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.aux_sym_7328) (h_step_44540 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) (j : ℕ) :
    (E.algHomDef_215 f V j - E.algHomDef_215 f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.algHomDef_215 f V j - E.algHomDef_215 f V (j + 1)) ∧
      E.algHomDef_215 f V j - E.algHomDef_215 f V (j + 1) ≤ E.expDef_32 (E.aux_sym_7328 - E.m₁) := by
  have h_step_25930 := aux_le_lem_2098 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.fld_2271
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have h_step_54573 := aux_le_lem_1159 E (E.aux_sym_7328 - E.m₁)
  unfold algHomDef_215
  by_cases hj : aux_sym_141.aux_sym_239.aux_sym_7782 (E.aux_sym_6684 f V) (E.aux_sym_1039 V) ≤ j
  · rw [aux_sym_141.aux_sym_239.aux_eq_zero_lem_866 hj, aux_sym_141.aux_sym_239.aux_eq_zero_lem_866 (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := aux_le_lem_5830 (E.aux_sym_6684 f V) hj
    rw [aux_sym_141.aux_sym_239.aux_eq_lem_7010 hi h1 h2]
    have hdi : E.aux_sym_6684 f V i ≠ 0 := by
      rw [aux_sym_141.aux_sym_239.aux_eq_lem_4242] at h2
      omega
    have hfi : f (E.auxDef_11666 V i).1 (E.auxDef_11666 V i).2 ≠ 0 := by
      simpa only [aux_sym_6684, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, aux_sym_4074⟩ := le_of_alg_hom_lem_83 E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := aux_le_lem_7484 E (E.auxDef_11666 V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expDef_32 (E.auxDef_11666 V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact aux_sym_4074.trans (aux_le_lem_7856 E (by omega))

theorem le_of_alg_hom_lem_15 {ι : Type} [Fintype ι] {f : ι → AuxNs2220 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.AlgHomStruct2 f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) (j : ℕ) :
    E.algHomDef_215 (sumDef_185 f) V j ≤ F * Λ / E.P := by
  have h_step_25930 := aux_le_lem_2098 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.fld_2153
  have aux_sym_10764 : ∀ k < E.aux_sym_1039 V, E.aux_sym_6684 (sumDef_185 f) V k ≠ 0 →
      E.expDef_32 ((E.auxDef_11666 V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.auxDef_11666 V k).1 (E.auxDef_11666 V k).2 ≠ 0 := by
      simpa only [aux_sym_6684, if_pos hk, sumDef_185] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.aux_sym_4953 a _ _ ha
  have h_step_19583 : ∀ i < E.aux_sym_1039 V, E.aux_sym_6684 (sumDef_185 f) V i ≠ 0 → E.algHomDef_72 (sumDef_185 f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold algHomDef_72
    split_ifs with h_step_35130
    · exact div_le_div_of_nonneg_right ((aux_le_lem_7856 E (Nat.le_succ _)).trans (aux_sym_10764 i hi hdi)) hP.le
    · push_neg at h_step_35130
      obtain ⟨k, hk, hdk⟩ := h_step_35130
      have aux_sym_9143 := le_of_alg_hom_lem_30 E hi
      have aux_sym_6640 : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at aux_sym_6640
      have hk' := aux_sym_10764 k (lt_trans hk hi) hdk
      simp only [auxDef_11666] at hk' ⊢
      have e1 : E.expDef_32 (V.2 - k * E.m₁) = E.P * E.expDef_32 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← aux_eq_lem_3821]
        congr 1
        generalize k * E.m₁ = M at aux_sym_6640 ⊢
        generalize i * E.m₁ = M' at aux_sym_6640 aux_sym_9143 ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at aux_sym_6640 ⊢
        generalize i * E.m₁ = M' at aux_sym_6640 aux_sym_9143 ⊢
        omega
      have h3 := aux_le_lem_7856 E e2
      have h4 := aux_le_lem_7856 E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.algHomDef_215 (sumDef_185 f) V j ≤ E.algHomDef_215 (sumDef_185 f) V 0 :=
        (le_of_alg_hom_lem_59 E (sumDef_185 f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.aux_sym_1039 V), (E.aux_sym_6684 (sumDef_185 f) V i : ℝ) * E.algHomDef_72 (sumDef_185 f) V i := by
        unfold algHomDef_215
        exact aux_sym_141.aux_sym_239.aux_sym_10503
    _ ≤ ∑ i ∈ Finset.range (E.aux_sym_1039 V), (E.aux_sym_6684 (sumDef_185 f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.aux_sym_6684 (sumDef_185 f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (h_step_19583 i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.algHomFinsetSumDef_4 (sumDef_185 f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← eq_of_alg_hom_lem_66 E (sumDef_185 f) hV]
        unfold aux_sym_141.aux_sym_239.aux_sym_7782
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.aux_sym_2897 V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem eq_zero_of_alg_hom_lem_3 (f : AuxNs2220 L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.aux_sym_7328) (h_step_44540 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.auxDef_252) {k : ℕ} (hk : k < E.aux_sym_1039 V) (h_step_40333 : E.aux_sym_6684 f V k ≠ 0) :
    (∀ j, E.algHomDef_200 f V k j ≤ E.algHomDef_215 f V j) ∧ (∀ j, E.algHomFinsetSumDef_4 f V ≤ j → E.algHomDef_200 f V k j = 0) ∧
      ∀ j, E.algHomDef_200 f V k j - E.algHomDef_200 f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.algHomDef_200 f V k j - E.algHomDef_200 f V k (j + 1) ∧
          E.algHomDef_200 f V k j - E.algHomDef_200 f V k (j + 1) ≤ E.expDef_32 (E.auxDef_11666 V k).2) := by
  have h_step_25930 := aux_le_lem_2098 E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.fld_2271
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.aux_sym_1039 V, 0 ≤ E.algHomDef_72 f V i := fun i _ => le_of_alg_hom_lem_80 E f V i
  have hanti : ∀ i k, i ≤ k → k < E.aux_sym_1039 V → E.algHomDef_72 f V k ≤ E.algHomDef_72 f V i :=
    fun i k hik hk => le_of_alg_hom_lem_89 E f hV hik hk
  have hle : ∀ j, E.algHomDef_200 f V k j ≤ E.algHomDef_215 f V j := fun j =>
    (aux_sym_141.aux_sym_239.aux_le_lem_10108 (hμ k hk) j).trans (aux_sym_141.aux_sym_239.aux_le_lem_5737 hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [eq_zero_of_alg_hom_lem_38 E f hV hj] at h1
    have h0 : 0 ≤ E.algHomDef_200 f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, aux_sym_4074⟩ := le_of_alg_hom_lem_83 E f V k
    have htμ : E.g.β / E.sc.T ≤ E.algHomDef_72 f V k := by
      have hbl := aux_le_lem_7484 E (E.auxDef_11666 V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expDef_32 (E.auxDef_11666 V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases aux_sym_141.aux_sym_239.aux_sym_5660 hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans aux_sym_4074⟩

end aux_sym_10207.AuxNs3964

end
