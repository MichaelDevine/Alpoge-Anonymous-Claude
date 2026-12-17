module
public import Proofs.NumberField.NumberFieldFinrankIdeal18
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem exp_eq_lem_50 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ aux_sym_7900 v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem aux_ne_zero_lem_166 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v aux_sym_6589 => ?_
  obtain ⟨a, ha, ho⟩ := exp_eq_lem_50 v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at aux_sym_6589
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem aux_iff_lem_1759 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ aux_sym_7900 v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  obtain ⟨a, ha, ho⟩ := exp_eq_lem_50 v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem aux_le_lem_6058 (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < aux_sym_7900 v (j - 1728)) : 0 ≤ aux_sym_7900 v j := by
  rw [aux_iff_lem_1759]
  have h1 := (aux_iff_lem_1759 v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem aux_eq_zero_lem_673 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : aux_sym_7900 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [aux_sym_7900, h1]

private theorem aux_ne_zero_lem_1066 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : numberFieldDef_110 v j) : aux_sym_7900 v j ≠ 0 ∨ aux_sym_7900 v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem sum_le_lem_159 {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem aux_le_lem_3280 (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    auxDef_3661 (auxDef_13828 (6 * p) j₁) + auxDef_3661 (auxDef_4839 (6 * p) M j₁) ≤
      numberFieldFinrankIdealDef_24 M p j₁ j₂ +
        auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := auxDef_13828 (6 * p) j₁
  set B := auxDef_4839 (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | aux_sym_7900 v (6 * p : F) = 0 ∧
    -(M : ℤ) < aux_sym_7900 v j₁ ∧ -(M : ℤ) < aux_sym_7900 v j₂ ∧ (numberFieldDef_110 v j₁ ∨ numberFieldDef_110 v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | aux_sym_7900 v j₂ ≤ -(M : ℤ)} with h_step_45197
  have hS₂ : S₂.Finite := (aux_ne_zero_lem_166 j₂).subset fun v aux_sym_6589 => by
    simp only [h_step_45197, Set.mem_ofPred_eq] at aux_sym_6589 ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((aux_ne_zero_lem_166 j₁).union (aux_ne_zero_lem_166 (j₁ - 1728))).union
      ((aux_ne_zero_lem_166 j₂).union (aux_ne_zero_lem_166 (j₂ - 1728)))).subset fun v aux_sym_6589 => ?_
    rcases aux_sym_6589.2.2.2 with h | h
    · exact Or.inl (aux_ne_zero_lem_1066 h)
    · exact Or.inr (aux_ne_zero_lem_1066 h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      aux_sym_7900 v (6 * p : F) = 0 := fun v h => by
    have h1 := aux_eq_zero_lem_673 v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < aux_sym_7900 v j₁ → numberFieldDef_110 v j₁ → v ∈ S₁ ∪ S₂ := fun v hn hlt aux_sym_2720 => by
    by_cases h₂ : -(M : ℤ) < aux_sym_7900 v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl aux_sym_2720⟩
    · exact Or.inr (show aux_sym_7900 v j₂ ≤ -(M : ℤ) by omega)
  have h_step_1526 : ∀ v ∈ A, 0 ≤ aux_sym_7900 v j₁ := fun v aux_sym_6589 => by
    rcases aux_sym_6589.2 with h | h | h
    · omega
    · omega
    · exact aux_le_lem_6058 v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (aux_sym_6589 | aux_sym_6589)
    · refine hsplit v aux_sym_6589.1 (by have := h_step_1526 v aux_sym_6589; omega) ?_
      rcases aux_sym_6589.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := aux_sym_6589
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v h_step_3190 h_step_47838
    have := h_step_1526 v h_step_3190
    have := h_step_47838.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold auxDef_3661 numberFieldFinrankIdealDef_24
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (sum_le_lem_159 g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem aux_eq_lem_3668 (M p : ℕ) (j₁ j₂ : F) :
    numberFieldFinrankIdealDef_24 M p j₁ j₂ = numberFieldFinrankIdealDef_24 M p j₂ j₁ := by
  unfold numberFieldFinrankIdealDef_24
  congr 1
  refine finsum_congr fun v => ?_
  have h : (aux_sym_7900 v (6 * p : F) = 0 ∧ -(M : ℤ) < aux_sym_7900 v j₁ ∧ -(M : ℤ) < aux_sym_7900 v j₂ ∧
      (numberFieldDef_110 v j₁ ∨ numberFieldDef_110 v j₂)) ↔ (aux_sym_7900 v (6 * p : F) = 0 ∧
      -(M : ℤ) < aux_sym_7900 v j₂ ∧ -(M : ℤ) < aux_sym_7900 v j₁ ∧ (numberFieldDef_110 v j₂ ∨ numberFieldDef_110 v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end AuxNs3019
