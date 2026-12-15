import Proofs.SchemesCurves.ParshinCombinatoricsGraphChain
import Proofs.WittSubspace.ParshinWittSubspaceNs18
import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088
import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting WittSubspaceNs2
open scoped Classical

def IsFinPlaceIdealValIffPred2 : Prop := IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus ArtinGaloisStruct462 K → (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → P.WittSubspaceNs42 F X.x →
    IsSumSchemeExistsPred C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus ArtinGaloisStruct462 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        IsWittSubspaceExistsPred110 P X (genus ArtinGaloisStruct462 K) l ν m

section

variable {F : Type} [Field F] {C : SmoothCurve F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem abelian_heights_prop_lem_478 {ν : ℕ} (h : IsSchemeExistsPred8 C O ν) : IsSumSchemeExistsPred C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem abelian_heights_le_lem_430 (h : IsSumSchemeExistsPred C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem witt_subspace_exists_lem_100 (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ combinatorics_graph_le_lem_538 g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold combinatorics_graph_le_lem_538
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem witt_subspace_le_lem_866 (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ combinatorics_graph_le_lem_538 g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := witt_subspace_exists_lem_100 hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem witt_subspace_le_lem_648 (hg : 2 ≤ g) (s : ℝ) : combinatorics_graph_le_lem_538 g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold combinatorics_graph_le_lem_538
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem convex_measure_prop_lem (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : WittSubspaceNs18 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.combinatorics_graph_le_lem_538 ≤ combinatorics_graph_le_lem_538 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := witt_subspace_exists_lem_100 hg s
  have ConvexMeasureNs1902 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 ConvexMeasureNs1902.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ κ : WittSubspaceNs18 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ ConvexMeasureNs1902.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [WittSubspaceNs18.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, linear_recurrence_eq_lem_486, fun j hj => linear_recurrence_eq_lem_500 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 ConvexMeasureNs1902
  have mvpoly_poly_eq_lem_1986 : κ.α ≤ α := le_of_mul_le_mul_right (linear_recurrence_eq_lem_320 ▸ f1) ConvexMeasureNs1902
  have polynomial_rings_eq_lem_4406 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ ConvexMeasureNs1902]; linarith
  have polynomial_rings_eq_lem_3516 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [linear_recurrence_eq_lem_500 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have polynomial_rings_exists_lem_690 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.witt_subspace_le_lem_100 mvpoly_poly_eq_lem_1986 2) (linear_recurrence_eq_lem_486 ▸ polynomial_rings_eq_lem_3516) (by positivity) (by positivity)
  have core_arithmetic_le_lem_4402 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have val_fld_2500 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' ConvexMeasureNs1902]
    rw [div_le_iff₀ hε] at matrix_eq_zero_lem_168
    linarith
  have val_fld_2352 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, WittSubspaceNs18.combinatorics_graph_le_lem_538]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n g ν : ℕ} {P : Plane F K n}
  {X : Frame ArtinGaloisStruct462 K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem witt_subspace_lt_lem_40 (h : IsWittSubspaceExistsPred110 P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : IsWittSubspaceExistsPred110 P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v core_arithmetic_eq_lem_15176 hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v core_arithmetic_eq_lem_15176 hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((core_arithmetic_eq_lem_15176.val_lt_of_irred_lem q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v core_arithmetic_eq_lem_15176 hq hq').sq⟩⟩

theorem witt_subspace_prop_of_sum_lem_18 (J : ℕ) (h : IsWittSubspaceExistsPred110 P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : CoreArithmeticNs928 P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), witt_subspace_lt_lem_40 (ν := 0) h (by simp), by simp [WittSubspaceNs18.combinatorics_graph_le_lem_538, WittSubspaceNs18.z, WittSubspaceNs18.α, WittSubspaceNs18.ν, this]⟩

end

end Arithmetic2.Parshin.WittSubspaceLawsNs2
