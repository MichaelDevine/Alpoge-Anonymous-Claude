module
public import Proofs.Convex.ConvexLogFinsetEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetSumNs9
open Finset Real LogFinsetNs3 ConvexLogNs
open scoped Classical

variable {Ω γ : Type}

theorem sum_lem_156 (μ : aux_sym_4778 Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.aux_decl_2 W).aux_sym_10912 E = ∑ y ∈ μ.supp.image W,
      (∑ p ∈ (μ.supp ×ˢ μ.supp).filter (fun p => (W p.1 = y ∧ W p.2 = y) ∧ E p), μ.w p.1 * μ.w p.2) /
        μ.aux_sym_10912 (fun ω => W ω = y) := by
  show ∑ p ∈ ((μ.supp ×ˢ μ.supp).filter fun p => W p.1 = W p.2).filter E,
    μ.w p.1 * μ.w p.2 / (μ.aux_sym_10912 fun ω => W ω = W p.1) = _
  rw [Finset.filter_filter, ← Finset.sum_fiberwise_of_maps_to (g := fun p => W p.1) (t := μ.supp.image W)
    (fun p hp => Finset.mem_image_of_mem W (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, ⟨h12, hE⟩, h1⟩
      exact ⟨hp, ⟨h1, h12.symm.trans h1⟩, hE⟩
    · rintro ⟨hp, ⟨h1, h2⟩, hE⟩
      exact ⟨hp, ⟨h1.trans h2.symm, hE⟩, h1⟩
  · rw [(Finset.mem_filter.mp hp).2.1.1]

theorem sum_iff_lem_26 (μ : aux_sym_4778 Ω) (B : Ω → Prop) (W : Ω → γ) :
    (μ.aux_decl_2 W).aux_sym_10912 (fun p => ¬ (B p.1 ↔ B p.2)) = ∑ y ∈ μ.supp.image W,
      2 * (μ.aux_sym_10912 fun ω => B ω ∧ W ω = y) * ((μ.aux_sym_10912 fun ω => W ω = y) - μ.aux_sym_10912 fun ω => B ω ∧ W ω = y) /
        μ.aux_sym_10912 (fun ω => W ω = y) := by
  rw [sum_lem_156]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  set A := μ.supp.filter fun ω => B ω ∧ W ω = y
  set A' := μ.supp.filter fun ω => ¬ B ω ∧ W ω = y
  have hdis : Disjoint (A ×ˢ A') (A' ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, A', Finset.mem_filter, Finset.mem_product] at h1 h2
    exact h2.1.2.1 h1.1.2.1
  have hsplit := aux_eq_lem_8289 μ B (fun ω => W ω = y)
  have ha : (∑ ω ∈ A, μ.w ω) = μ.aux_sym_10912 fun ω => B ω ∧ W ω = y := by simp [A, aux_sym_4778.aux_sym_10912]
  have ha' : (∑ ω ∈ A', μ.w ω) = μ.aux_sym_10912 fun ω => ¬ B ω ∧ W ω = y := by simp [A', aux_sym_4778.aux_sym_10912]
  refine (Finset.sum_congr (s₂ := A ×ˢ A' ∪ A' ×ˢ A) ?_ (fun _ _ => rfl)).trans ?_
  · ext p
    simp only [A, A', Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    tauto
  rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product, ← Finset.sum_mul_sum,
    ← Finset.sum_mul_sum, ha, ha']
  rw [show (μ.aux_sym_10912 fun ω => W ω = y) - (μ.aux_sym_10912 fun ω => B ω ∧ W ω = y) = μ.aux_sym_10912 fun ω => ¬ B ω ∧ W ω = y by
    linarith]
  ring

theorem aux_iff_lem_383 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (B : Ω → Prop) (W : Ω → γ) :
    μ.auxDef_13926 B W ≤ logDef_113 ((μ.aux_decl_2 W).aux_sym_10912 (fun p => ¬ (B p.1 ↔ B p.2))) := by
  rw [sum_eq_lem_809 μ hμ, sum_iff_lem_26 μ]
  set m : γ → ℝ := fun y => μ.aux_sym_10912 fun ω => W ω = y with h_step_11530
  set a : γ → ℝ := fun y => μ.aux_sym_10912 fun ω => B ω ∧ W ω = y with h_step_6211
  have hm0 : ∀ y, 0 ≤ m y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha0 : ∀ y, 0 ≤ a y := fun y => Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ham : ∀ y, a y ≤ m y := fun y => by
    have := aux_eq_lem_8289 μ B (fun ω => W ω = y)
    have : 0 ≤ μ.aux_sym_10912 fun ω => ¬ B ω ∧ W ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    simp only [h_step_6211, h_step_11530]; linarith
  have aux_sym_2439 : ∀ y, 0 ≤ a y / m y := fun y => div_nonneg (ha0 y) (hm0 y)
  have aux_sym_1386 : ∀ y, a y / m y ≤ 1 := fun y => div_le_one_of_le₀ (ham y) (hm0 y)
  have hsum : ∑ y ∈ μ.supp.image W, m y = 1 := by
    rw [← hμ.2]
    have := sum_eq_lem_695 μ (fun _ => True) W
    simp only [true_and] at this
    rw [this]
    unfold aux_sym_4778.aux_sym_10912
    simp
  calc ∑ y ∈ μ.supp.image W, m y * binEntropy (a y / m y)
      ≤ ∑ y ∈ μ.supp.image W, m y * logDef_113 (2 * (a y / m y) * (1 - a y / m y)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (aux_le_lem_10126 (aux_sym_2439 y) (aux_sym_1386 y)) (hm0 y)
    _ ≤ logDef_113 (∑ y ∈ μ.supp.image W, m y * (2 * (a y / m y) * (1 - a y / m y))) := by
        have := convex_lem_2.le_map_sum (t := μ.supp.image W) (w := m)
          (p := fun y => 2 * (a y / m y) * (1 - a y / m y)) (fun y _ => hm0 y) hsum
          (fun y _ => Set.mem_Ici.mpr (mul_nonneg (mul_nonneg zero_le_two (aux_sym_2439 y)) (by linarith [aux_sym_1386 y])))
        simpa only [smul_eq_mul] using this
    _ = logDef_113 (∑ y ∈ μ.supp.image W, 2 * a y * (m y - a y) / m y) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hm0 y) with h | h
        · rw [← h]; simp
        · field_simp

theorem aux_eq_lem_7349 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (W : Ω → γ) : (μ.aux_decl_2 W).aux_sym_10912 (fun _ => True) = 1 := by
  rw [sum_lem_156, ← hμ.2]
  have hs := sum_eq_lem_695 μ (fun _ => True) W
  simp only [true_and] at hs
  have aux_sym_3246 : (μ.aux_sym_10912 fun _ => True) = ∑ ω ∈ μ.supp, μ.w ω := by simp [aux_sym_4778.aux_sym_10912]
  rw [← aux_sym_3246, ← hs]
  refine Finset.sum_congr rfl fun y _ => ?_
  set S := μ.supp.filter fun ω => W ω = y
  have hm : (μ.aux_sym_10912 fun ω => W ω = y) = ∑ ω ∈ S, μ.w ω := by simp [S, aux_sym_4778.aux_sym_10912]
  have key : ∀ s : Finset (Ω × Ω), s = S ×ˢ S →
      (∑ p ∈ s, μ.w p.1 * μ.w p.2) / (μ.aux_sym_10912 fun ω => W ω = y) = μ.aux_sym_10912 fun ω => W ω = y := by
    intro s hs
    rw [hs, Finset.sum_product, ← Finset.sum_mul_sum, ← hm]
    rcases eq_or_lt_of_le (show 0 ≤ μ.aux_sym_10912 fun ω => W ω = y from Finset.sum_nonneg fun ω _ => hμ.1 ω) with h | h
    · rw [← h]; simp
    · field_simp
  apply key
  ext p
  simp only [S, Finset.mem_filter, Finset.mem_product, and_true]
  tauto

end AuxNs3019.AuxNs6261.FinsetSumNs9
