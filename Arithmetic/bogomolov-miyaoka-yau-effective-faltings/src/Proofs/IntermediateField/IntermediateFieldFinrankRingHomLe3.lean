import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter Module AuxNs6291 IntermediateField AuxNs5946
open scoped Classical Pointwise

namespace AuxNs3149

theorem aux_sym_110 {m n : ℕ} {ε x y h c : ℝ} (hε : 0 < ε) (hm : 1 < ε * m) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (aux_sym_7472 : ((m * n + 1 : ℕ) : ℝ) * x ≤ ((m * n : ℕ) : ℝ) * y + n * h + c) :
    x - y ≤ ε * h + |c| := by
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have h_step_16847 := mul_nonneg hε.le hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at aux_sym_7472
    linarith
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : (1 : ℝ) ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp at hm
        linarith
      · exact_mod_cast h0
    push_cast at aux_sym_7472
    have hN : (1 : ℝ) ≤ m * n := by nlinarith
    have h1 : 0 ≤ n * h * (ε * m - 1) := mul_nonneg (mul_nonneg (by linarith) hh) (by linarith)
    have h2 : 0 ≤ (m * n - 1) * |c| := mul_nonneg (by linarith) hc0
    have h3 : (m * n : ℝ) * (x - y) ≤ (m * n) * (ε * h + |c|) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith)

variable {I : Type} {U : Filter I} {K : Type} [Field K] {φ : I → K → aux_sym_7787}

theorem eventually_eq_of_finset_lem (hH : ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
      (∀ᶠ i in U, 0 ≤ aux_decl_381 (φ i) S ∧ aux_decl_381 (φ i) (S * T) = aux_decl_381 (φ i) S + aux_decl_381 (φ i) T) ∧
      (AuxNs188 S T → ∃ C, ∀ᶠ i in U, aux_decl_381 (φ i) S ≤ aux_decl_381 (φ i) T + C))
    (h1 : ∀ f i, aux_decl_381 (φ i) {f} = 0) (R : Finset K) {r : K} (hr : r ∈ R) (hr0 : r ≠ 0) :
    ∀ k : ℕ, ∀ᶠ i in U, aux_decl_381 (φ i) (R ^ k) = k * aux_decl_381 (φ i) R := by
  intro k
  induction k with
  | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h1]; simp
  | succ k ih =>
    filter_upwards [ih, (hH (R ^ k) R ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩ ⟨r, hr, hr0⟩).1]
      with i hi hi'
    rw [pow_succ, hi'.2, hi]
    push_cast
    ring

end AuxNs3149

open AuxNs3149 in
theorem aux_sym_6893 : auxDef_4231 := by
  intro hA hH hM h_step_6888 h_step_41642 I U K _ _ _ φ κ _ a hφ halg A f hf h_step_47938 ε hε
  obtain ⟨S, T, hSA, h_step_8167, ⟨s0, h_step_976, hs0⟩, ⟨t0, h_step_3644, aux_sym_9449⟩, hfe⟩ := hf
  have hSn : ∃ s ∈ S, s ≠ 0 := ⟨s0, h_step_976, hs0⟩
  have h_step_30236 : ∃ s ∈ T, s ≠ 0 := ⟨t0, h_step_3644, aux_sym_9449⟩
  have h_step_54445 : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
      ∀ i : K →+* Ω, aux_sym_181 (fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T)) ≤
        aux_sym_181 fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) := by
    intro L Ω _ _ _ t ht i
    have h0 := h_step_47938 L Ω t ht i
    have heq : (fun b : aux_sym_3292 L t => f ⟨Ω, i, aux_sym_7835 b.1⟩) = fun b =>
        Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) - Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T) :=
      funext fun b => aux_lem_11285 i hfe (aux_sym_7835 b.1)
    rw [heq] at h0
    have h_step_54115 := ((hM K L Ω t ht i).2 S s0 h_step_976 hs0).1
    have hTs := ((hM K L Ω t ht i).2 T t0 h_step_3644 aux_sym_9449).1
    have aux_sym_2765 := hA.mean L Ω t ht
    have hsub := aux_sym_2765.map₂ (fun x y => x - y) _ _ (by simp) h_step_54115 hTs
    have aux_sym_1264 := aux_sym_2765.fld_1035.add _ _ hsub hTs
    have e2 : ((fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) -
        Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T)) + fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ T)) =
        fun b : aux_sym_3292 L t => Real.log (AuxNs147.aux_decl_213 ⟨Ω, i, aux_sym_7835 b.1⟩ S) := by
      funext b
      simp
    rw [e2] at aux_sym_1264
    linarith
  have : Fintype κ := Fintype.ofFinite κ
  set H : Finset K := insert 1 (Finset.univ.image a) with h_step_41540
  have h_step_21721 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hadj : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rw [h_step_41540, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact one_mem _
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
        exact subset_adjoin _ _ hx
    · rw [adjoin_le_iff]
      rintro x ⟨j, rfl⟩
      exact subset_adjoin _ _ (by simp [h_step_41540])
  have h_step_37029 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := by
    rw [hadj]
    exact halg
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h_step_32829 : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨g, n, hg, hdom⟩ := h_step_6888 K S T H m h_step_21721 hSn h_step_30236 h_step_37029 h_step_54445
  obtain ⟨h_step_6656, h_step_43708, h_step_2822⟩ := hH I U K φ κ a hφ halg
  have h_step_49382 : ∃ s ∈ {g} * T ^ (m * n + 1), s ≠ 0 :=
    ⟨g * t0 ^ (m * n + 1), Finset.mul_mem_mul (Finset.mem_singleton_self g) (Finset.pow_mem_pow h_step_3644),
      mul_ne_zero hg (pow_ne_zero _ aux_sym_9449)⟩
  have h_step_29079 : ∃ s ∈ S ^ (m * n) * H ^ n, s ≠ 0 :=
    ⟨s0 ^ (m * n) * 1 ^ n, Finset.mul_mem_mul (Finset.pow_mem_pow h_step_976) (Finset.pow_mem_pow h_step_21721),
      by simp [hs0]⟩
  have h_step_38948 : ∃ s ∈ H, s ≠ 0 := ⟨1, h_step_21721, one_ne_zero⟩
  have hgn : ∃ s ∈ ({g} : Finset K), s ≠ 0 := ⟨g, Finset.mem_singleton_self g, hg⟩
  have h_step_43576 : ∀ (R : Finset K) (r : K), r ∈ R → r ≠ 0 → ∀ k : ℕ, ∃ s ∈ R ^ k, s ≠ 0 :=
    fun R r hr hr0 k => ⟨r ^ k, Finset.pow_mem_pow hr, pow_ne_zero _ hr0⟩
  obtain ⟨C', hC'⟩ := (h_step_6656 _ _ h_step_49382 h_step_29079).2 hdom
  have aux_sym_4936 := (h_step_6656 {g} (T ^ (m * n + 1)) hgn (h_step_43576 T t0 h_step_3644 aux_sym_9449 _)).1
  have aux_sym_7699 := (h_step_6656 (S ^ (m * n)) (H ^ n) (h_step_43576 S s0 h_step_976 hs0 _) (h_step_43576 H 1 h_step_21721 one_ne_zero _)).1
  have aux_sym_5665 := eventually_eq_of_finset_lem h_step_6656 h_step_43708 T h_step_3644 aux_sym_9449 (m * n + 1)
  have pS := eventually_eq_of_finset_lem h_step_6656 h_step_43708 S h_step_976 hs0 (m * n)
  have h_step_46027 := eventually_eq_of_finset_lem h_step_6656 h_step_43708 H h_step_21721 one_ne_zero n
  have aux_sym_3125 := (h_step_6656 S T hSn h_step_30236).1
  have aux_sym_10039 := (h_step_6656 T S h_step_30236 hSn).1
  have aux_sym_1700 := (h_step_6656 H S h_step_38948 hSn).1
  have aux_sym_2954 := h_step_2822 κ a
  have tot := h_step_41642 I U K φ κ a hφ halg S T hSn h_step_30236 f hfe
  refine ⟨|C'|, S ∪ T, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hSA h_step_8167
  filter_upwards [hC', aux_sym_4936, aux_sym_7699, aux_sym_5665, pS, h_step_46027, aux_sym_3125, aux_sym_10039, aux_sym_1700, aux_sym_2954, tot] with
    i hC h_step_15724 h_step_22615 h_step_1140 h_step_11997 h_step_31737 h_step_13240 h_step_25620 h_step_23620 h_step_48414 h_step_46115
  intro E _ _ _ T' aux_sym_7472
  obtain ⟨hsupp, h_step_25190⟩ := h_step_46115 E T' aux_sym_7472
  refine ⟨hsupp, ?_⟩
  rw [h_step_25190]
  have h_step_715 : ((m * n + 1 : ℕ) : ℝ) * aux_decl_381 (φ i) T ≤ ((m * n : ℕ) : ℝ) * aux_decl_381 (φ i) S +
      n * aux_decl_381 (φ i) H + C' := by
    rw [h_step_15724.2, h_step_22615.2, h_step_1140, h_step_11997, h_step_31737, h_step_43708] at hC
    linarith
  have hk := aux_sym_110 hε h_step_32829 h_step_25620.1 h_step_13240.1 h_step_23620.1 h_step_715
  have h_step_22997 : aux_decl_381 (φ i) H = ht fun j => φ i (a j) := h_step_48414
  rw [h_step_22997] at hk
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

end aux_sym_5167.AuxNs6225.aux_sym_170
