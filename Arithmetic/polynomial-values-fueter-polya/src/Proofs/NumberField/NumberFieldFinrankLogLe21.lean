module

public import Proofs.NumberField.NumberFieldMvpolyFinrank124

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Height IsDedekindDomain Real Module aux_sym_5167.AuxNs1866

namespace AuxNs4835

variable {L : Type} [Field L] [NumberField L]

theorem aux_le_lem_5018 (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ sumDef_93 S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem aux_le_lem_7942 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    sumDef_93 (S₁ ∪ S₂) ≤ sumDef_93 S₁ + sumDef_93 S₂ := by
  have h := finsum_mem_union_inter (f := aux_sym_4393) h₁ h₂
  have h0 := aux_le_lem_5018 (S₁ ∩ S₂)
  unfold sumDef_93 at *
  linarith

theorem aux_le_lem_7855 {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    sumDef_93 S₁ ≤ sumDef_93 S₂ := by
  have hu := finsum_mem_union (f := aux_sym_4393) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := aux_le_lem_5018 (S₂ \ S₁)
  unfold sumDef_93 at *
  linarith

theorem i_union_sum_le_of_finset_lem_5 {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : sumDef_93 (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, sumDef_93 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sumDef_93]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := aux_le_lem_7942 (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem aux_lem_21093 (hF : numberFieldDef_177) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : prodDef_77 ρ x ≠ 0) : (auxDef_8720 ρ x).Finite := by
  have h : auxDef_8720 ρ x = ⋃ a, {v | aux_sym_7900 v (x - aux_decl_388 ρ a) ≠ 0} := by
    ext v
    simp [auxDef_8720]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem aux_lem_26318 (hF : numberFieldDef_177) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : auxDef_1262 ρ) :
    (auxDef_7956 ρ).Finite := by
  have h : auxDef_7956 ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ aux_sym_7900 v (aux_decl_388 ρ a - aux_decl_388 ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, aux_sym_6589⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, aux_sym_6589⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v aux_sym_6589 => aux_sym_6589.2

theorem i_union_sum_le_lem (hF : numberFieldDef_177) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : auxDef_1262 ρ)
    {x₀ : L} (hx₀ : prodDef_77 ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, prodDef_77 ρ (x i) ≠ 0) :
    sumDef_93 (auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i)) ≤ sumDef_93 (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀) +
      ∑ i, sumDef_93 (auxDef_8720 ρ (x i) \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀)) := by
  set S := auxDef_7956 ρ ∪ auxDef_8720 ρ x₀
  have hS : S.Finite := (aux_lem_26318 hF ρ hρ).union (aux_lem_21093 hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (auxDef_8720 ρ (x i) \ S).Finite :=
    fun i _ => (aux_lem_21093 hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), auxDef_8720 ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), auxDef_8720 ρ (x i) \ S := by
    rintro v (aux_sym_6589 | aux_sym_6589)
    · exact Or.inl (Or.inl aux_sym_6589)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp aux_sym_6589
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := aux_le_lem_7855 (hS.union hU) hsub
  have h2 := aux_le_lem_7942 hS hU
  have h3 := i_union_sum_le_of_finset_lem_5 Finset.univ _ hP
  linarith

theorem sum_eq_lem_915 {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (aux_sym_9001 ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (aux_sym_9001 ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [aux_sym_9001, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [aux_sym_9001, hi]


theorem aux_le_lem_7252 {N k : ℕ} (h : AuxNs5459 N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem sum_le_lem_310 {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem aux_le_lem_2384 {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have h_step_12468 := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem aux_le_lem_9436 {T U s aux_sym_10453 J M AuxStruct242 D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + aux_sym_10453)
    (h₃ : aux_sym_10453 ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + AuxStruct242)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : AuxStruct242 ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have h_step_22780 : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with h_step_14735
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [h_step_14735]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have aux_sym_6640 : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have aux_sym_5952 : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_6640
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left h_step_22780 aux_sym_6640
    linarith
  have h_step_25043 : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left aux_sym_5952 hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end AuxNs4835


open AuxNs4835 in
theorem aux_lem_26733 : AuxNs4835 := by
  intro h_step_52281 h_step_366 h_step_20001 h_step_8232 hF N k e κ hN
  obtain ⟨c, hc⟩ := h_step_20001 k
  obtain ⟨h_step_7257, hBA, hB0⟩ := aux_le_lem_7252 hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [h_step_52427]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with h_step_53776
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← h_step_53776, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx h_step_7688
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, auxDef_13439 ρ (x i) with h_step_53689
  have h_step_8519 : ∀ i, 0 ≤ auxDef_13439 ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => h_step_8519 i
  have aux_sym_7333 : 0 ≤ sumDef_41 ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have h_step_39941 : ∀ i, logHeight₁ (x i) ≤ auxDef_13439 ρ (x i) + l ∧
      sumDef_41 ρ ≤ 3 * (k + 1) * (auxDef_13439 ρ (x i) + l) := by
    intro i
    have h := h_step_52281 L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have h_step_31735 : ∀ i, sumDef_93 (auxDef_8720 ρ (x i) \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀)) ≤
      (1 - δ) * auxDef_13439 ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := h_step_366 L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact aux_le_lem_2384 hA hBA hl h_step_52427 h
  have h₃ : ∑ i, sumDef_93 (auxDef_8720 ρ (x i) \ (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * auxDef_13439 ρ (x i) + l) := Finset.sum_le_sum fun i _ => h_step_31735 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h_step_53689]
        simp
  have h₄ : sumDef_93 (auxDef_7956 ρ ∪ auxDef_8720 ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine sum_le_lem_310 (fun i => auxDef_13439 ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have aux_sym_8036 : 0 ≤ auxDef_13439 ρ (x i) + e := add_nonneg (h_step_8519 i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) aux_sym_8036
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine sum_le_lem_310 (fun i => auxDef_13439 ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := h_step_39941 i
    have aux_sym_8036 : 0 ≤ logHeight₁ (x i) + sumDef_41 ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) aux_sym_8036
    have h4 : logHeight₁ (x i) + sumDef_41 ρ + e ≤ (3 * k + 4) * auxDef_13439 ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : sumDef_41 ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine sum_le_lem_310 (fun i => auxDef_13439 ρ (x i)) fun i => ?_
    linarith [(h_step_39941 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (auxDef_13439 ρ (x i) + l) := Finset.sum_le_sum fun i _ => (h_step_39941 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← h_step_53689]
        simp
  have h₅ : logHeight (aux_sym_9001 ρ x) ≤ sumDef_41 ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : aux_sym_9001 ρ x 0 = 1 := by simpa [aux_sym_9001] using hρ.1
    have h := h_step_8232 L (aux_sym_9001 ρ x) h0
    rw [sum_eq_lem_915] at h
    exact h
  have h₂ := i_union_sum_le_lem hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := aux_le_lem_9436 hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl h_step_7688 h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : auxDef_13439 ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => h_step_8519 i) (Finset.mem_univ 0)
  linarith [(h_step_39941 0).1]

end aux_sym_5167.AuxNs4620
