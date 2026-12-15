module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs280
open ComplexAnalyticNs196

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem supp_sum_mem_lem (p : Ω → Prop) [DecidablePred p] : card_abs_prod_le_lem p = #(univ.filter p) / Fintype.card Ω := by
  unfold card_abs_prod_le_lem; congr

theorem convex_measure_eq_zero_lem_322 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : card_abs_prod_le_lem p = card_abs_prod_le_lem q :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))

theorem convex_measure_iff_lem_124 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : card_abs_prod_le_lem p ≤ card_abs_prod_le_lem q := by
  classical
  simp only [supp_sum_mem_lem]; gcongr; exact h _

theorem sum_exists_lem_184 (s : Finset ι) (p : ι → Ω → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (p i) := by
  classical
  simp only [supp_sum_mem_lem, ← sum_div, ← Nat.cast_sum]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun ω hω => ?_).trans card_biUnion_le))
    (Nat.cast_nonneg _)
  simpa [mem_biUnion] using hω

theorem card_sum_eq_lem_38 (e : Ω ≃ Ω') (p : Ω' → Prop) : card_abs_prod_le_lem (fun ω => p (e ω)) = card_abs_prod_le_lem p := by
  classical
  simp only [supp_sum_mem_lem, ← Fintype.card_subtype]
  rw [Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl), Fintype.card_congr e]

theorem sum_eq_lem_1160 [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    card_abs_prod_le_lem (fun ω => p (A ω)) = ∑ b with p b, card_abs_prod_le_lem fun ω => A ω = b := by
  classical
  simp only [supp_sum_mem_lem, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) fun ω hω => by simpa using hω]
  congr 2
  refine sum_congr rfl fun b hb => congrArg card ?_
  ext ω
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact ⟨And.right, fun h => ⟨h ▸ hb, h⟩⟩

theorem card_eq_lem_210 (h_step_hyp_41136 : Ω) : card_abs_prod_le_lem (fun ω => ω = h_step_hyp_41136) = 1 / Fintype.card Ω := by
  classical
  rw [supp_sum_mem_lem, card_eq_one.2 ⟨h_step_hyp_41136, by ext; simp⟩, Nat.cast_one]

theorem combinatorics_graph_eq_of_surj_lem {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : card_abs_prod_le_lem (fun a => p (f a)) = card_abs_prod_le_lem p := by
  classical
  have hc : ∀ b, card_abs_prod_le_lem (fun a => f a = b) = card_abs_prod_le_lem (fun a => f a = 0) := fun b => by
    obtain ⟨a₀, rfl⟩ := hf b
    exact (card_sum_eq_lem_38 (Equiv.addRight a₀) _).symm.trans (convex_measure_eq_zero_lem_322 fun a => by simp)
  have h1 : (Fintype.card G' : ℝ) * card_abs_prod_le_lem (fun a => f a = 0) = 1 := by
    have h := sum_eq_lem_1160 f (fun _ => True)
    rw [supp_sum_mem_lem, filter_true_of_mem fun _ _ => trivial, card_univ, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      filter_true_of_mem fun _ _ => trivial, sum_congr rfl fun b _ => hc b, sum_const, card_univ, nsmul_eq_mul] at h
    exact h.symm
  rw [sum_eq_lem_1160 f p, sum_congr rfl fun b _ => hc b, sum_const, nsmul_eq_mul, supp_sum_mem_lem p,
    eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_assoc, mul_comm (card_abs_prod_le_lem _), h1, mul_one]

theorem prod_eq_lem_18 [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    card_abs_prod_le_lem (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, card_abs_prod_le_lem (p i) := by
  classical
  rw [supp_sum_mem_lem, show (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) by
    ext; simp]
  simp [supp_sum_mem_lem, prod_div_distrib]

theorem sum_mem_lem_1128 (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (card_abs_prod_le_lem fun ω => Y ω = a) := by
  classical
  rw [H]
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 ha; exact hs ω
  · rw [supp_sum_mem_lem, filter_false_of_mem fun ω _ (h : Y ω = a) => ha (h ▸ mem_image_of_mem Y (mem_univ ω))]
    simp

theorem tendsto_eq_of_prime_zmod_lem [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => card_abs_prod_le_lem fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have hs : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem φ (mem_univ b)
  rw [funext fun k => sum_mem_lem_1128 (fun ω => φ (A k ω)) _ fun ω => hs _, sum_mem_lem_1128 φ _ hs]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  have hk : ∀ k, (card_abs_prod_le_lem fun ω => φ (A k ω) = a) = ∑ b with φ b = a, card_abs_prod_le_lem fun ω => A k ω = b :=
    fun k => sum_eq_lem_1160 (A k) fun b => φ b = a
  rw [funext hk, show (card_abs_prod_le_lem fun b => φ b = a) = ∑ b with φ b = a, card_abs_prod_le_lem fun b' : β => b' = b from
    sum_eq_lem_1160 id fun b => φ b = a]
  exact tendsto_finsetSum _ fun b _ => by rw [card_eq_lem_210]; exact h b

theorem abs_sum_ne_lem_2 [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    card_abs_prod_le_lem (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |card_abs_prod_le_lem (fun ω => f ω = b) - card_abs_prod_le_lem fun ω => f' ω = b| := by
  classical
  set c : (Ω → β) → β → ℕ := fun g b => #(univ.filter fun ω => g ω = b) with hc
  set m : β → ℕ := fun b => min (c f b) (c f' b) with hm
  have hψ : ∀ g : Ω → β, (∀ b, m b ≤ c g b) →
      ∃ u : (Σ b, Fin (m b)) → Ω, Function.Injective u ∧ ∀ p, g (u p) = p.1 := by
    intro g hg
    have ψ := fun b => (Function.Embedding.nonempty_of_card_le (α := Fin (m b)) (β := {ω // g ω = b})
      (by simpa [Fintype.card_subtype] using hg b)).some
    refine ⟨fun p => (ψ p.1 p.2).1, ?_, fun p => (ψ p.1 p.2).2⟩
    rintro ⟨b, i⟩ ⟨b', i'⟩ h_ne_zero_hyp_1932
    have h_ne_zero_hyp_1932 : ((ψ b i) : Ω) = ψ b' i' := h_ne_zero_hyp_1932
    obtain rfl : b = b' := (ψ b i).2.symm.trans (by rw [h_ne_zero_hyp_1932]; exact (ψ b' i').2)
    exact congrArg (Sigma.mk b) ((ψ b).injective (Subtype.ext h_ne_zero_hyp_1932))
  obtain ⟨u, hu, hfu⟩ := hψ f fun b => min_le_left _ _
  obtain ⟨u', hu', h_step_hyp_4250⟩ := hψ f' fun b => min_le_right _ _
  obtain ⟨g, hg⟩ := (show (Set.range u).MapsTo (Function.extend u u' id) ↑(univ : Finset Ω) from
    fun _ _ => mem_coe.2 (mem_univ _)).exists_equiv_extend_of_card_eq card_univ.symm (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
      rw [hu.extend_apply, hu.extend_apply] at h
      rw [hu' h])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ), ?_⟩
  have he : ∀ p, f' (g (u p)) = f (u p) := fun p => by rw [hg _ ⟨p, rfl⟩, hu.extend_apply, h_step_hyp_4250, hfu]
  have hM : (#(univ.filter fun ω => f' (g ω) ≠ f ω) : ℝ) + ∑ b, (m b : ℝ) ≤ Fintype.card Ω := by
    have hR : #(univ.image u) = ∑ b, m b := by
      rw [card_image_of_injective _ hu, card_univ, Fintype.card_sigma]; simp
    rw [← Nat.cast_sum, ← hR, ← Nat.cast_add, Nat.cast_le, ← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; rintro ω hω hR
      obtain ⟨p, -, rfl⟩ := mem_image.1 hR; exact (mem_filter.1 hω).2 (he p)
  have hN : (Fintype.card Ω : ℝ) = ∑ b, (c f b : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise fun _ _ => mem_univ (f _)]
  have h_abs_hyp_36 := sum_le_sum fun b (_ : b ∈ univ) =>
    show (c f b : ℝ) - m b ≤ |(c f b : ℝ) - c f' b| by
      rw [hm, Nat.cast_min]; rcases le_total (c f b : ℝ) (c f' b) with h | h <;> simp [h, le_abs_self]
  rw [sum_sub_distrib] at h_abs_hyp_36
  simp only [supp_sum_mem_lem, ← sub_div, abs_div, Nat.abs_cast, ← sum_div]
  exact div_le_div_of_nonneg_right (by simpa using (by linarith : _ ≤ ∑ b, |(c f b : ℝ) - c f' b|))
    (Nat.cast_nonneg _)

theorem CombinatoricsGraphStruct20 (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α) (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) →
      card_abs_prod_le_lem (fun ω => Y ω ≠ Z ω) ≤ δ → IsConvexMeasureLePred86 Y Z ≤ ε := by
  have hc : ContinuousAt (fun x : ℝ => Real.binEntropy x + x * Real.log n) 0 :=
    (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).continuousAt
  obtain ⟨η, hη, val_fld_128⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨η / 2, half_pos hη, fun {Ω α} _ Y Z s hs hY hpr => ?_⟩
  have hq := convex_measure_le_lem_3616 fun ω => Y ω ≠ Z ω
  have hf := val_fld_128 (x := card_abs_prod_le_lem fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hq]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at hf
  have diff_on_diff_exists_lem_8 : Real.log #s ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos #s with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 hs)
  have h := log_card_ne_lem_4 Y Z id s hY
  simp only [id] at h
  nlinarith [le_abs_self (Real.binEntropy (card_abs_prod_le_lem fun ω => Y ω ≠ Z ω) + (card_abs_prod_le_lem fun ω => Y ω ≠ Z ω) * Real.log n),
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hq]

end PlacedTensorLiouville.CombinatoricsGraphNs280
