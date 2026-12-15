module
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
public import Proofs.MatrixLinear.WittSubspaceNs586ConvexMeasureNs1988

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_lt_lem_2 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem measurable_lt_lem_8 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem witt_subspace_eq_of_sum_lem_14 (w : ConvexMeasureNs106 dep → ℝ) (s : CombinatoricsGraphNs4 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_50 (ω : ι → ℝ) (s s' : CombinatoricsGraphNs4 dep) : matrixLinearDef_1512 p ω (s + s') = matrixLinearDef_1512 p ω s + matrixLinearDef_1512 p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_122 (s s' : CombinatoricsGraphNs4 dep) : affineHeight p (s + s') = affineHeight p s + affineHeight p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem core_arithmetic_eq_lem_12004 (ω : ι → ℝ) (β : ConvexMeasureNs106 dep) (e : ℕ) :
    matrixLinearDef_1512 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [matrixLinearDef_1512, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem prime_le_lem_80 (l l' : ι) : wittSubspaceDef_564 {l} l' = if l' = l then 1 else 0 := by simp [wittSubspaceDef_564]

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_ne_zero_lem_34 (l l' : ι) : 0 ≤ wittSubspaceDef_564 {l} l' := by
  rw [prime_le_lem_80]
  split_ifs <;> norm_num

theorem core_arithmetic_le_lem_2874 {s : CombinatoricsGraphNs4 dep} {β : ConvexMeasureNs106 dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s := by
  have hp := convex_measure_lt_lem_2 (p := p)
  rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : ConvexMeasureNs106 dep => s γ * (wittSubspaceDef_564 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (core_arithmetic_ne_zero_lem_34 _ _) (by positivity))) (Finset.mem_univ β))
  rw [prime_le_lem_80, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def CoreArithmeticNs786 (u : ι → ℕ) (s : CombinatoricsGraphNs4 dep) : Prop := ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def CoreArithmeticNs3566 (u : ι → ℕ) (s : CombinatoricsGraphNs4 dep) : Prop := CoreArithmeticNs786 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_22774 : MatrixLinearStruct30 (CoreArithmeticNs786 p (dep := dep)) where
  zero l := by simp [matrixLinearDef_1512]
  add u u' s s' h h' l := by
    rw [prime_eq_lem_50, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem CoreArithmeticNs786.finrank_le_lem_112 {u : ι → ℕ} {s : CombinatoricsGraphNs4 dep} (h : CoreArithmeticNs786 p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := convex_measure_lt_lem_2 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [matrixLinearDef_1512] at h1

omit [Fintype ι] in
theorem core_arithmetic_prop_lem_84 (u u' : ι → ℕ) (s s' : CombinatoricsGraphNs4 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : CoreArithmeticNs786 p u s) (h' : CoreArithmeticNs786 p u' s') :
    CoreArithmeticNs3566 p (u + u') (s + s') :=
  ⟨core_arithmetic_eq_lem_22774.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.finrank_le_lem_112 hu) (h'.finrank_le_lem_112 hu')⟩

omit [Fintype ι] in
theorem core_arithmetic_prop_lem_1126 (β : ConvexMeasureNs106 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    CoreArithmeticNs786 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := convex_measure_lt_lem_2 (p := p)
  intro l
  rw [core_arithmetic_eq_lem_12004, prime_le_lem_80]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def ArtinGaloisNs1516 (a s : CombinatoricsGraphNs4 dep) : Prop := (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a) ∧ affineHeight p a ≤ affineHeight p s

variable (p) in
def IsPrimeLtPred10 (a s : CombinatoricsGraphNs4 dep) : Prop := (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a) ∧ affineHeight p a < affineHeight p s

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_24424 : MatrixLinearStruct30 (ArtinGaloisNs1516 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [prime_eq_lem_50, prime_eq_lem_50, h.1, h'.1], by
    rw [prime_eq_lem_122, prime_eq_lem_122]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_9960 (a b s s' : CombinatoricsGraphNs4 dep) (h : IsPrimeLtPred10 p a s) (h' : ArtinGaloisNs1516 p b s') : IsPrimeLtPred10 p (a + b) (s + s') :=
  ⟨fun l => by rw [prime_eq_lem_50, prime_eq_lem_50, h.1, h'.1], by
    rw [prime_eq_lem_122, prime_eq_lem_122]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem CoreArithmeticNs3566.core_arithmetic_prop_lem_3514 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep} (h : CoreArithmeticNs3566 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    IsPrimeLtPred10 p (Finsupp.single β 1) s := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have IsPolyCoeffNatDegLePred6 : ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) (Finsupp.single β 1) := fun l => by
    have := core_arithmetic_prop_lem_1126 (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_12004, prime_le_lem_80, ite_eq_left rfl, Nat.cast_one, one_mul]
  have h_eq_hyp_3328 : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := core_arithmetic_le_lem_2874 (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra coeff_ne_zero_of_val_lem
      rw [IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_12004, prime_le_lem_80, ite_eq_right (Ne.symm coeff_ne_zero_of_val_lem), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ measurable_lt_lem_8] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (h_eq_hyp_3328 γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (h_eq_hyp_3328 γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, core_arithmetic_eq_lem_12004, prime_le_lem_80, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨IsPolyCoeffNatDegLePred6, ?_⟩
  have e : affineHeight p (Finsupp.single β 1) = β.1.2 * matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s := by
    rw [hβ, affineHeight, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : ConvexMeasureNs106 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (wittSubspaceDef_564 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [prime_le_lem_80, ite_eq_left (h_eq_hyp_3328 γ hγ).1]
    ring
  rw [e, matrixLinearDef_1512, affineHeight, witt_subspace_eq_of_sum_lem_14, witt_subspace_eq_of_sum_lem_14, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (h_eq_hyp_3328 γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem CoreArithmeticNs786.sum_le_lem_10 {l : ι} {n : ℕ} {s : CombinatoricsGraphNs4 dep} (h : CoreArithmeticNs786 p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have h1 : (p : ℝ) ≤ matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, prime_le_lem_80]
  gcongr
  split_ifs <;> norm_num

theorem abs_sum_le_lem_210 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
