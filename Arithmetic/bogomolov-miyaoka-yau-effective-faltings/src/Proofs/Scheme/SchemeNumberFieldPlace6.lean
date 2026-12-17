import Proofs.Scheme.SchemeNumberFieldKaehler8
import Proofs.NumberField.NumberFieldPlaceMvpoly104
import Proofs.Scheme.IntegralSchemeIntermediateField
import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9
open scoped Classical

def placeFinsetSumDef : Prop := ringHomDef_95 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : AuxNs1909 F K n) (X : Frame aux_sym_7787 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ y, P.AuxNs243 F y ↔ y ∈ Set.range j) → P.AuxNs243 F X.x →
    schemeLocalRingFinsetDef C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (aux_sym_2928 aux_sym_7787 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        auxDef_4647 P X (aux_sym_2928 aux_sym_7787 K) l ν m

section

variable {F : Type} [Field F] {C : AuxNs2369 F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem aux_lem_21781 {ν : ℕ} (h : schemeDef_136 C O ν) : schemeLocalRingFinsetDef C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem aux_le_lem_3471 (h : schemeLocalRingFinsetDef C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem aux_lem_16373 (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ aux_sym_2102 g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold aux_sym_2102
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem aux_le_lem_6779 (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ aux_sym_2102 g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := aux_lem_16373 hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem aux_sym_5563 (hg : 2 ≤ g) (s : ℝ) : aux_sym_2102 g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold aux_sym_2102
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem aux_decl_82 (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : AuxNs75 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.aux_sym_2102 ≤ aux_sym_2102 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, aux_sym_5952⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := aux_lem_16373 hg s
  have aux_sym_9461 : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 aux_sym_9461.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ κ : AuxNs75 g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ aux_sym_9461.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [AuxNs75.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, aux_sym_5336, fun j hj => aux_sym_5555 j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 aux_sym_9461
  have aux_sym_8407 : κ.α ≤ α := le_of_mul_le_mul_right (aux_sym_3657 ▸ f1) aux_sym_9461
  have aux_sym_6691 : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ aux_sym_9461]; linarith
  have aux_sym_5404 : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [aux_sym_5555 i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have aux_sym_9087 : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.aux_le_lem_980 aux_sym_8407 2) (aux_sym_5336 ▸ aux_sym_5404) (by positivity) (by positivity)
  have aux_sym_7089 : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have aux_sym_4226 : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' aux_sym_9461]
    rw [div_le_iff₀ hε] at aux_sym_5952
    linarith
  have aux_sym_3940 := mul_le_mul_of_nonneg_left aux_sym_6691 (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, AuxNs75.aux_sym_2102]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n g ν : ℕ} {P : AuxNs1909 F K n}
  {X : Frame aux_sym_7787 K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem aux_lem_7680 (h : auxDef_4647 P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : auxDef_4647 P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v aux_sym_6589 hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v aux_sym_6589 hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((aux_sym_6589.aux_lem_166 q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v aux_sym_6589 hq hq').sq⟩⟩

theorem of_finset_sum_lem_6 (J : ℕ) (h : auxDef_4647 P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : AuxNs1701 P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), aux_lem_7680 (ν := 0) h (by simp), by simp [AuxNs75.aux_sym_2102, AuxNs75.z, AuxNs75.α, AuxNs75.ν, this]⟩

end

end aux_sym_5167.AuxNs6225.aux_sym_3661
