module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs4
open Finset Real
open scoped Classical

theorem log_sum_le_of_finset_lem_17 {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have h_step_17208 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases h_step_17208.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have aux_sym_8036 : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast aux_sym_8036.card_pos
  have aux_sym_5952 : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have h_step_39682 : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [h_step_39682] at aux_sym_5952
  simp only [smul_eq_mul, ← Finset.mul_sum] at aux_sym_5952
  have aux_sym_5417 : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at aux_sym_5952
    exact le_of_mul_le_mul_left aux_sym_5952 (by positivity)
  have aux_sym_4200 : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl aux_sym_4200, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem aux_le_lem_804 {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace aux_sym_4778
variable {Ω α β : Type}

theorem aux_eq_lem_12434 (μ : AuxNs3019.AuxNs6261.aux_sym_4778 Ω) (P E : Ω → Prop) :
    μ.aux_sym_10912 P = μ.aux_sym_10912 (fun ω => P ω ∧ E ω) + μ.aux_sym_10912 (fun ω => P ω ∧ ¬ E ω) := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem sum_eq_lem_787 (μ : AuxNs3019.AuxNs6261.aux_sym_4778 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.aux_sym_10912 (fun ω => E ω ∧ Y ω = y) = μ.aux_sym_10912 E := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem aux_eq_lem_10590 (μ : AuxNs3019.AuxNs6261.aux_sym_4778 Ω) (hμ : μ.sumDef_69) : μ.aux_sym_10912 (fun _ => True) = 1 := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem aux_eq_lem_1854 {γ : Type} (μ : AuxNs3019.AuxNs6261.aux_sym_4778 Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.aux_sym_6188 (fun ω => e (X ω)) = μ.aux_sym_6188 X := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_6188]
  have h_step_5657 : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [h_step_5657, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem log_sum_le_lem_66 (μ : AuxNs3019.AuxNs6261.aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.aux_sym_10912 fun ω => E ω ∧ Y ω = y) + μ.aux_sym_10912 (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have aux_sym_6647 : ∀ v ∈ F, v ∉ s → (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v h_step_28090 hvs
    simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, aux_sym_6589, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨h_step_28090, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 h_step_28090).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← aux_sym_6589]
    · rw [← aux_sym_6589]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_step_28090 hvs => by rw [aux_sym_6647 v h_step_28090 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_step_28090 hvs => aux_sym_6647 v h_step_28090 hvs).symm
  have h3 : ∑ v ∈ F, (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω) = μ.aux_sym_10912 fun ω => E ω ∧ Y ω = y := by
    simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 aux_sym_6589).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v aux_sym_6589 => ?_) ?_) hk
    · exact (Finset.mem_filter.1 aux_sym_6589).2
    · intro v aux_sym_6589 v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub aux_sym_6589)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact log_sum_le_of_finset_lem_17 s _ k hnn hcard

end aux_sym_4778

variable {Ω α β : Type}

theorem log_le_lem_317 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (h_step_52168 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (aux_sym_3246 : #(μ.supp.image X) ≤ n) :
    μ.auxDef_13926 X Y ≤ Real.log 2 + Real.log M + μ.aux_sym_10912 (fun ω => ¬ G ω) * Real.log n := by
  have h_step_21078 : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) aux_sym_3246
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.aux_sym_10912 P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.aux_sym_10912 fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.aux_sym_10912 fun ω => ¬ G ω ∧ Y ω = y with hh
  have h_step_23817 : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v) - negMulLog (μ.aux_sym_10912 fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [aux_sym_4778.aux_eq_lem_12434 μ _ G]
      exact aux_le_lem_804 (hnn _) (hnn _)
    have hY : μ.aux_sym_10912 (fun ω => Y ω = y) = g y + h y := by
      rw [aux_sym_4778.aux_eq_lem_12434 μ _ G]
      simp only [hg, hh, AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := log_sum_le_of_finset_lem_17 (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := aux_sym_4778.log_sum_le_lem_66 μ hμ X Y G y M (h_step_52168 y)
    have hB := aux_sym_4778.log_sum_le_lem_66 μ hμ X Y (fun ω => ¬ G ω) y n (by convert h_step_21078 y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.aux_sym_10912 fun ω => (X ω, Y ω) = v)) (by
      intro v aux_sym_6589
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 aux_sym_6589
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum h_step_23817
  rw [Finset.sum_sub_distrib] at key
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.auxDef_13926, AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_6188]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.aux_sym_10912 G := aux_sym_4778.sum_eq_lem_787 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.aux_sym_10912 fun ω => ¬ G ω := aux_sym_4778.sum_eq_lem_787 μ _ Y
  have h_step_25190 := aux_sym_4778.aux_eq_lem_12434 μ (fun _ => True) G
  simp only [true_and] at h_step_25190
  rw [aux_sym_4778.aux_eq_lem_10590 μ hμ] at h_step_25190
  have h_step_14570 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have h_step_51441 : μ.aux_sym_10912 G ≤ 1 := by linarith
  nlinarith

theorem log_eq_lem_37 {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem eq_of_finset_lem_306 (s : Finset Ω) (E : Ω → Prop) :
    (aux_sym_4778.aux_sym_250 s).aux_sym_10912 E = #(s.filter E) / #s := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_10912, AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_250, Finset.sum_const, nsmul_eq_mul]
  ring

theorem of_finset_lem_257 (s : Finset Ω) (hs : s.Nonempty) : (aux_sym_4778.aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_250, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem eq_of_finset_lem_164 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem eq_of_finset_lem_114 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem log_of_finset_lem (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_6188 (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_6188 (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have h_step_50788 : S.Nonempty := hA.product (hB.product hC)
  have h_step_35682 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_step_5657 : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, aux_sym_6589, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, aux_sym_6589⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, aux_sym_6589⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, aux_sym_6589, rfl⟩
  have h_step_16837 : ∀ v, ∀ b ∈ B, (aux_sym_4778.aux_sym_250 S).aux_sym_10912 (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (aux_sym_4778.aux_sym_250 S).aux_sym_10912 (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [eq_of_finset_lem_306, eq_of_finset_lem_306]
    have e1 := eq_of_finset_lem_114 A B C (fun p => F p = v) hb
    have e2 := eq_of_finset_lem_164 A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self h_step_35682.ne', mul_one]
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.aux_sym_6188]
  have hsupp : (aux_sym_4778.aux_sym_250 S).supp = S := rfl
  rw [hsupp, h_step_5657, Finset.sum_product]
  have h_step_12338 : ∀ v, ∑ b ∈ B, negMulLog ((aux_sym_4778.aux_sym_250 S).aux_sym_10912 fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((aux_sym_4778.aux_sym_250 S).aux_sym_10912 fun ω => F (ω.1, ω.2.2) = v) +
        (aux_sym_4778.aux_sym_250 S).aux_sym_10912 (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [h_step_16837 v b hb], Finset.sum_const, nsmul_eq_mul,
      log_eq_lem_37 h_step_35682]
  rw [Finset.sum_congr rfl fun v _ => h_step_12338 v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := aux_sym_4778.sum_eq_lem_787 (aux_sym_4778.aux_sym_250 S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, aux_sym_4778.aux_eq_lem_10590 _ (of_finset_lem_257 S h_step_50788), one_mul]

end Uniform

theorem of_finset_lem_46 {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [AuxNs3019.AuxNs6261.aux_sym_4778.auxDef_13926]
  have hrel := aux_sym_4778.aux_eq_lem_1854 (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_6188 (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_6188 (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, log_of_finset_lem A B C hA hB hC (fun p => (X p, Y p)),
    log_of_finset_lem A B C hA hB hC Y]
  ring

end AuxNs3019.AuxNs6261.LogFinsetNs4
