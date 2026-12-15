module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphUniformNs
open Finset Real
open scoped Classical

theorem log_card_sum_le_lem_18 {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have h_ne_zero_hyp_604 : 0 ≤ Q := Finset.sum_nonneg hq
  rcases h_ne_zero_hyp_604.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have coeff_ne_zero_of_val_lem : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast coeff_ne_zero_of_val_lem.card_pos
  have matrix_eq_zero_lem_168 : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have h_step_hyp_44948 : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [h_step_hyp_44948] at matrix_eq_zero_lem_168
  simp only [smul_eq_mul, ← Finset.mul_sum] at matrix_eq_zero_lem_168
  have diff_on_diff_exists_lem_8 : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at matrix_eq_zero_lem_168
    exact le_of_mul_le_mul_left matrix_eq_zero_lem_168 (by positivity)
  have matrix_linear_eq_lem_5150 : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl matrix_linear_eq_lem_5150, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem combinatorics_graph_le_lem_240 {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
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

namespace CoreArithmeticNs1810
variable {Ω α β : Type}

theorem combinatorics_graph_eq_lem_4704 (μ : Corollaries.SumProduct.CoreArithmeticNs1810 Ω) (P E : Ω → Prop) :
    μ.normDef_24 P = μ.normDef_24 (fun ω => P ω ∧ E ω) + μ.normDef_24 (fun ω => P ω ∧ ¬ E ω) := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem sum_mem_lem_1876 (μ : Corollaries.SumProduct.CoreArithmeticNs1810 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.normDef_24 (fun ω => E ω ∧ Y ω = y) = μ.normDef_24 E := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem inj_eq_lem_340 (μ : Corollaries.SumProduct.CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) : μ.normDef_24 (fun _ => True) = 1 := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem abelian_heights_eq_of_inj_lem_4 {γ : Type} (μ : Corollaries.SumProduct.CoreArithmeticNs1810 Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.artinGaloisDef_934 (fun ω => e (X ω)) = μ.artinGaloisDef_934 X := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.artinGaloisDef_934]
  have h_step_hyp_6472 : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [h_step_hyp_6472, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem log_sum_le_lem_176 (μ : Corollaries.SumProduct.CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.normDef_24 fun ω => E ω ∧ Y ω = y) + μ.normDef_24 (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have witt_subspace_eq_zero_lem_174 : ∀ v ∈ F, v ∉ s → (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v h_step_hyp_31844 hvs
    simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, core_arithmetic_eq_lem_15176, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨h_step_hyp_31844, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 h_step_hyp_31844).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← core_arithmetic_eq_lem_15176]
    · rw [← core_arithmetic_eq_lem_15176]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_step_hyp_31844 hvs => by rw [witt_subspace_eq_zero_lem_174 v h_step_hyp_31844 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v h_step_hyp_31844 hvs => witt_subspace_eq_zero_lem_174 v h_step_hyp_31844 hvs).symm
  have h3 : ∑ v ∈ F, (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω) = μ.normDef_24 fun ω => E ω ∧ Y ω = y := by
    simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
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
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v core_arithmetic_eq_lem_15176 => ?_) ?_) hk
    · exact (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
    · intro v core_arithmetic_eq_lem_15176 v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub core_arithmetic_eq_lem_15176)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact log_card_sum_le_lem_18 s _ k hnn hcard

end CoreArithmeticNs1810

variable {Ω α β : Type}

theorem log_le_lem_636 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (h_step_hyp_58940 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (core_arithmetic_eq_lem_7230 : #(μ.supp.image X) ≤ n) :
    μ.abelianHeightsDef_846 X Y ≤ Real.log 2 + Real.log M + μ.normDef_24 (fun ω => ¬ G ω) * Real.log n := by
  have h_step_hyp_23802 : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) core_arithmetic_eq_lem_7230
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.normDef_24 P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.normDef_24 fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.normDef_24 fun ω => ¬ G ω ∧ Y ω = y with hh
  have h_step_hyp_26934 : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v) - negMulLog (μ.normDef_24 fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [CoreArithmeticNs1810.combinatorics_graph_eq_lem_4704 μ _ G]
      exact combinatorics_graph_le_lem_240 (hnn _) (hnn _)
    have hY : μ.normDef_24 (fun ω => Y ω = y) = g y + h y := by
      rw [CoreArithmeticNs1810.combinatorics_graph_eq_lem_4704 μ _ G]
      simp only [hg, hh, Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := log_card_sum_le_lem_18 (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := CoreArithmeticNs1810.log_sum_le_lem_176 μ hμ X Y G y M (h_step_hyp_58940 y)
    have hB := CoreArithmeticNs1810.log_sum_le_lem_176 μ hμ X Y (fun ω => ¬ G ω) y n (by convert h_step_hyp_23802 y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.normDef_24 fun ω => (X ω, Y ω) = v)) (by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum h_step_hyp_26934
  rw [Finset.sum_sub_distrib] at key
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.abelianHeightsDef_846, Corollaries.SumProduct.CoreArithmeticNs1810.artinGaloisDef_934]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.normDef_24 G := CoreArithmeticNs1810.sum_mem_lem_1876 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.normDef_24 fun ω => ¬ G ω := CoreArithmeticNs1810.sum_mem_lem_1876 μ _ Y
  have h_le_hyp_7034 := CoreArithmeticNs1810.combinatorics_graph_eq_lem_4704 μ (fun _ => True) G
  simp only [true_and] at h_le_hyp_7034
  rw [CoreArithmeticNs1810.inj_eq_lem_340 μ hμ] at h_le_hyp_7034
  have h_le_hyp_3986 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have h_le_hyp_14222 : μ.normDef_24 G ≤ 1 := by linarith
  nlinarith

theorem log_eq_lem_70 {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem combinatorics_graph_eq_lem_4428 (s : Finset Ω) (E : Ω → Prop) :
    (CoreArithmeticNs1810.ncard_eq_lem s).normDef_24 E = #(s.filter E) / #s := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.normDef_24, Corollaries.SumProduct.CoreArithmeticNs1810.ncard_eq_lem, Finset.sum_const, nsmul_eq_mul]
  ring

theorem abelian_heights_ne_zero_lem_274 (s : Finset Ω) (hs : s.Nonempty) : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.ncard_eq_lem, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem combinatorics_graph_eq_lem_2162 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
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

theorem combinatorics_graph_eq_lem_1458 (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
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

theorem log_eq_lem_106 (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).artinGaloisDef_934 (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).artinGaloisDef_934 (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have h_nonempty_hyp_44 : S.Nonempty := hA.product (hB.product hC)
  have h_lt_hyp_1470 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_step_hyp_6472 : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, core_arithmetic_eq_lem_15176⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, core_arithmetic_eq_lem_15176⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, core_arithmetic_eq_lem_15176, rfl⟩
  have h_eq_hyp_2926 : ∀ v, ∀ b ∈ B, (CoreArithmeticNs1810.ncard_eq_lem S).normDef_24 (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (CoreArithmeticNs1810.ncard_eq_lem S).normDef_24 (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [combinatorics_graph_eq_lem_4428, combinatorics_graph_eq_lem_4428]
    have e1 := combinatorics_graph_eq_lem_1458 A B C (fun p => F p = v) hb
    have e2 := combinatorics_graph_eq_lem_2162 A B C (fun p => F p = v)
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
    rw [mul_div_right_comm, mul_div_assoc, div_self h_lt_hyp_1470.ne', mul_one]
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.artinGaloisDef_934]
  have hsupp : (CoreArithmeticNs1810.ncard_eq_lem S).supp = S := rfl
  rw [hsupp, h_step_hyp_6472, Finset.sum_product]
  have h_abs_hyp_36 : ∀ v, ∑ b ∈ B, negMulLog ((CoreArithmeticNs1810.ncard_eq_lem S).normDef_24 fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((CoreArithmeticNs1810.ncard_eq_lem S).normDef_24 fun ω => F (ω.1, ω.2.2) = v) +
        (CoreArithmeticNs1810.ncard_eq_lem S).normDef_24 (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [h_eq_hyp_2926 v b hb], Finset.sum_const, nsmul_eq_mul,
      log_eq_lem_70 h_lt_hyp_1470]
  rw [Finset.sum_congr rfl fun v _ => h_abs_hyp_36 v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := CoreArithmeticNs1810.sum_mem_lem_1876 (CoreArithmeticNs1810.ncard_eq_lem S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, CoreArithmeticNs1810.inj_eq_lem_340 _ (abelian_heights_ne_zero_lem_274 S h_nonempty_hyp_44), one_mul]

end Uniform

theorem combinatorics_graph_eq_lem_694 {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [Corollaries.SumProduct.CoreArithmeticNs1810.abelianHeightsDef_846]
  have hrel := CoreArithmeticNs1810.abelian_heights_eq_of_inj_lem_4 (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).artinGaloisDef_934 (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).artinGaloisDef_934 (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, log_eq_lem_106 A B C hA hB hC (fun p => (X p, Y p)),
    log_eq_lem_106 A B C hA hB hC Y]
  ring

end Corollaries.SumProduct.CombinatoricsGraphUniformNs
