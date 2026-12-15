module
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
public import Proofs.MatrixLinear.WittSubspaceNs586ConvexMeasureNs1988Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_lt_lem_2 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem measurable_lt_lem_8 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem witt_subspace_eq_of_sum_lem_14 (w : ConvexMeasureNs106 dep → ℝ) (s : CombinatoricsGraphNs4 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_50 (ω : ι → ℝ) (s s' : CombinatoricsGraphNs4 dep) : matrixLinearDef_1512 p ω (s + s') = matrixLinearDef_1512 p ω s + matrixLinearDef_1512 p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prime_eq_lem_122 (s s' : CombinatoricsGraphNs4 dep) : affineHeight p (s + s') = affineHeight p s + affineHeight p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem core_arithmetic_eq_lem_12004 (ω : ι → ℝ) (β : ConvexMeasureNs106 dep) (e : ℕ) :
    matrixLinearDef_1512 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [matrixLinearDef_1512, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem prime_le_lem_80 (l l' : ι) : wittSubspaceDef_564 {l} l' = if l' = l then 1 else 0 := by
  unfold wittSubspaceDef_564; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_ne_zero_lem_34 (l l' : ι) : 0 ≤ wittSubspaceDef_564 {l} l' := by
  unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem core_arithmetic_le_lem_2874 {s : CombinatoricsGraphNs4 dep} {β : ConvexMeasureNs106 dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (wittSubspaceDef_564 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [prime_le_lem_80, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s := by
        rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14]
        exact Finset.single_le_sum
          (f := fun γ : ConvexMeasureNs106 dep => (s γ : ℝ) * (wittSubspaceDef_564 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (core_arithmetic_ne_zero_lem_34 _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def CoreArithmeticNs786 (u : ι → ℕ) (s : CombinatoricsGraphNs4 dep) : Prop :=
  ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def CoreArithmeticNs3566 (u : ι → ℕ) (s : CombinatoricsGraphNs4 dep) : Prop := CoreArithmeticNs786 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_22774 : MatrixLinearStruct30 (CoreArithmeticNs786 p (dep := dep)) :=
  ⟨fun l => by rw [matrixLinearDef_1512, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [prime_eq_lem_50, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem CoreArithmeticNs786.finrank_le_lem_112 {u : ι → ℕ} {s : CombinatoricsGraphNs4 dep} (h : CoreArithmeticNs786 p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := convex_measure_lt_lem_2 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, matrixLinearDef_1512, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem core_arithmetic_prop_lem_84 (u u' : ι → ℕ) (s s' : CombinatoricsGraphNs4 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : CoreArithmeticNs786 p u s)
    (h' : CoreArithmeticNs786 p u' s') : CoreArithmeticNs3566 p (u + u') (s + s') := by
  have h1 := h.finrank_le_lem_112 hu
  have h2 := h'.finrank_le_lem_112 hu'
  exact ⟨core_arithmetic_eq_lem_22774.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem core_arithmetic_prop_lem_1126 (β : ConvexMeasureNs106 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    CoreArithmeticNs786 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := convex_measure_lt_lem_2 (p := p)
  intro l
  rw [core_arithmetic_eq_lem_12004, prime_le_lem_80]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def ArtinGaloisNs1516 (a s : CombinatoricsGraphNs4 dep) : Prop :=
  (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a) ∧ affineHeight p a ≤ affineHeight p s

variable (p) in
def IsPrimeLtPred10 (a s : CombinatoricsGraphNs4 dep) : Prop :=
  (∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) a) ∧ affineHeight p a < affineHeight p s

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_24424 : MatrixLinearStruct30 (ArtinGaloisNs1516 p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [prime_eq_lem_50, h.1 l, h'.1 l],
      by simpa only [prime_eq_lem_122] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem core_arithmetic_eq_lem_9960 (a b s s' : CombinatoricsGraphNs4 dep) (h : IsPrimeLtPred10 p a s) (h' : ArtinGaloisNs1516 p b s') : IsPrimeLtPred10 p (a + b) (s + s') :=
  ⟨fun l => by simp only [prime_eq_lem_50, h.1 l, h'.1 l],
    by simpa only [prime_eq_lem_122] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem CoreArithmeticNs3566.core_arithmetic_prop_lem_3514 {β : ConvexMeasureNs106 dep} {s : CombinatoricsGraphNs4 dep}
    (h : CoreArithmeticNs3566 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    IsPrimeLtPred10 p (Finsupp.single β 1) s := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have IsPolyCoeffNatDegLePred6 : ∀ l, matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s = matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) (Finsupp.single β 1) := fun l => by
    have h1 := core_arithmetic_prop_lem_1126 (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_12004, prime_le_lem_80, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : ConvexMeasureNs106 dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := core_arithmetic_le_lem_2874 (p := p) hγ
    have h_step_hyp_6498 : γ.1.1 = β.1.1 := by
      by_contra coeff_ne_zero_of_val_lem
      rw [IsPolyCoeffNatDegLePred6, core_arithmetic_eq_lem_12004, prime_le_lem_80, if_neg (Ne.symm coeff_ne_zero_of_val_lem), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨h_step_hyp_6498, not_lt.1 fun hlt => ?_⟩
    rw [h_step_hyp_6498, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ measurable_lt_lem_8 hlt)]
  have h_abs_hyp_36 : ∀ γ : ConvexMeasureNs106 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (wittSubspaceDef_564 {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [prime_le_lem_80, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, h_step_hyp_46566, mvpoly_poly_ideal_exists_lem_42⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [prime_le_lem_80, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨IsPolyCoeffNatDegLePred6, ?_⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : affineHeight p (Finsupp.single β 1) = β.1.2 * matrixLinearDef_1512 p (wittSubspaceDef_564 {β.1.1}) s := by
    rw [hβ, affineHeight, Finsupp.weight_single, one_smul, mul_one_div]
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, matrixLinearDef_1512, affineHeight, witt_subspace_eq_of_sum_lem_14, witt_subspace_eq_of_sum_lem_14, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [h_abs_hyp_36 γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero h_step_hyp_46566
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast mvpoly_poly_ideal_exists_lem_42
    rw [h_abs_hyp_36 γ₀ h_step_hyp_46566]; gcongr

theorem CoreArithmeticNs786.sum_le_lem_10 {l : ι} {n : ℕ} {s : CombinatoricsGraphNs4 dep} (h : CoreArithmeticNs786 p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := convex_measure_lt_lem_2 (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ matrixLinearDef_1512 p (wittSubspaceDef_564 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [matrixLinearDef_1512, witt_subspace_eq_of_sum_lem_14]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : wittSubspaceDef_564 {l} β.1.1 ≤ 1 := by rw [prime_le_lem_80]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem abs_sum_le_lem_210 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
