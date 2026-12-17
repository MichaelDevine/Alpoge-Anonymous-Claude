module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace88

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace aux_sym_4778
variable {Ω α β γ : Type}

private theorem log_sum_eq_lem_40 (μ : aux_sym_4778 Ω) (X : Ω → α) :
    μ.aux_sym_6188 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω)) := by
  unfold aux_sym_6188
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.aux_sym_10912 fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.aux_sym_10912 fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, aux_sym_10912, neg_mul]

private theorem aux_eq_lem_14404 (μ : aux_sym_4778 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.aux_sym_6188 X = μ.aux_sym_6188 Y := by
  rw [log_sum_eq_lem_40, log_sum_eq_lem_40]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.aux_sym_10912 fun ω' => X ω' = X ω) = μ.aux_sym_10912 fun ω' => Y ω' = Y ω := by
    unfold aux_sym_10912; rw [Finset.filter_congr fun ω' h_step_22505 => h ω hω ω' h_step_22505]
  rw [this]

private theorem eq_of_finset_lem_306 (s : Finset Ω) (E : Ω → Prop) :
    (aux_sym_250 s).aux_sym_10912 E = (#(s.filter E) : ℝ) / #s := by
  simp [aux_sym_10912, aux_sym_250, div_eq_mul_inv]

private theorem of_finset_lem_257 {s : Finset Ω} (hs : s.Nonempty) : (aux_sym_250 s).sumDef_69 := by
  refine ⟨fun _ => by simp [aux_sym_250], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [aux_sym_250]; field_simp

private theorem sum_eq_lem_507 (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (aux_sym_5944 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((aux_sym_250 s).w ω * Real.log ((aux_sym_250 s).aux_sym_10912 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (aux_sym_250 u).aux_sym_6188 Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [log_sum_eq_lem_40, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((aux_sym_250 s).w ω * Real.log ((aux_sym_250 s).aux_sym_10912 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((aux_sym_250 u).w ω * Real.log ((aux_sym_250 u).aux_sym_10912 fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(aux_sym_5944 ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [eq_of_finset_lem_306, eq_of_finset_lem_306, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [aux_sym_250, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem eq_of_finset_lem_351 [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (aux_sym_9449 : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (aux_sym_5944 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (aux_sym_250 s).aux_sym_6188 Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (aux_sym_250 t).aux_sym_6188 Z + (#(s \ t) / #s : ℝ) * (aux_sym_250 (s \ t)).aux_sym_6188 Z := by
  have h1 := sum_eq_lem_507 s t Z ht aux_sym_9449 aux_sym_5944
  have h2 := sum_eq_lem_507 s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' h_step_22505 he => by
    simp only [Finset.mem_sdiff, hω, h_step_22505, true_and]; exact not_congr (aux_sym_5944 ω hω ω' h_step_22505 he))
  rw [log_sum_eq_lem_40]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem mem_of_finset_lem_11 [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (aux_sym_9449 : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (aux_sym_250 s).auxDef_13926 X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (aux_sym_250 t).auxDef_13926 X Y + (#(s \ t) / #s : ℝ) * (aux_sym_250 (s \ t)).auxDef_13926 X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold auxDef_13926
  rw [eq_of_finset_lem_351 s t _ ht aux_sym_9449 hu0 d1, eq_of_finset_lem_351 s t _ ht aux_sym_9449 hu0 d2]
  have e1 : (aux_sym_250 t).aux_sym_6188 (fun ω => (X ω, (Y ω, ω ∈ t))) = (aux_sym_250 t).aux_sym_6188 (fun ω => (X ω, Y ω)) :=
    aux_eq_lem_14404 _ fun ω hω ω' h_step_22505 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_step_22505
      simp [Prod.ext_iff, h1, h2]
  have e2 : (aux_sym_250 t).aux_sym_6188 (fun ω => (Y ω, ω ∈ t)) = (aux_sym_250 t).aux_sym_6188 Y :=
    aux_eq_lem_14404 _ fun ω hω ω' h_step_22505 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_step_22505
      simp [Prod.ext_iff, h1, h2]
  have aux_sym_7858 : (aux_sym_250 (s \ t)).aux_sym_6188 (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (aux_sym_250 (s \ t)).aux_sym_6188 (fun ω => (X ω, Y ω)) :=
    aux_eq_lem_14404 _ fun ω hω ω' h_step_22505 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_step_22505).2
      simp [Prod.ext_iff, h1, h2]
  have aux_sym_755 : (aux_sym_250 (s \ t)).aux_sym_6188 (fun ω => (Y ω, ω ∈ t)) = (aux_sym_250 (s \ t)).aux_sym_6188 Y :=
    aux_eq_lem_14404 _ fun ω hω ω' h_step_22505 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_step_22505).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, aux_sym_7858, aux_sym_755]; ring

private theorem log_le_lem_450 (hE : logDef_2) (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69)
    (aux_sym_8036 : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.auxDef_13926 X Y ≤ Real.log 2 + μ.auxDef_13926 X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have h_step_12413 : μ.auxDef_13926 (fun ω => (X ω, b ω)) Y = μ.auxDef_13926 (fun ω => (b ω, X ω)) Y := by
    unfold auxDef_13926
    rw [aux_eq_lem_14404 μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.aux_sym_6188 b ≤ Real.log 2 := h2.trans (by
    have hp := (aux_sym_8036.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [h_step_12413, hB] at hA
  linarith

private theorem sum_eq_of_finset_lem_144 (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end aux_sym_4778

namespace AuxNs343
variable {K : Type} [Field K] [NumberField K]

private def AuxNs5464 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : AuxNs343 K) (L : Finset (AuxNs343 K)) : Prop :=
  (∀ τ ∈ L, τ.AuxNs91 P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.auxDef_8551 P A B C ε κ R₀ ∨ τ.auxDef_14190 P ∨ τ.auxDef_5778 B C R₀)) ∧
    (L : Set (AuxNs343 K)).PairwiseDisjoint AuxNs343.A' ∧ L.biUnion AuxNs343.A' = σ.A'

private def finsetSumDef_61 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : AuxNs343 K)
    (L : Finset (AuxNs343 K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.aux_sym_7170 P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (aux_sym_61 t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def aux_sym_1882 (C : Finset K) (σ : AuxNs343 K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def finsetSumDef_159 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : AuxNs343 K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem le_of_finset_lem_52 (hE : logDef_2) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : AuxNs343 K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.aux_sym_3103 P B C := by
  have hμ : (σ.aux_decl_3 B C).sumDef_69 := aux_sym_4778.of_finset_lem_257 (hA.product (hB.product hC))
  unfold aux_sym_3103
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem eq_of_finset_lem_182 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : AuxNs343 K) (aux_sym_6589 : σ.AuxNs91 P A C) (hk : σ.auxDef_8551 P A B C ε κ R₀ ∨ σ.auxDef_14190 P ∨ σ.auxDef_5778 B C R₀) :
    AuxNs5464 P A B C ε κ R₀ σ {σ} ∧ finsetSumDef_61 P B C σ {σ} = σ.aux_sym_7170 P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨aux_sym_6589, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast aux_sym_6589.2.1.card_pos
    simp [finsetSumDef_61, this.ne']

private theorem eq_of_finset_lem_173 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : AuxNs343 K) (L : Finset (AuxNs343 K)) (hL : AuxNs5464 P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    AuxNs5464 P A B C ε κ R₀ σ L ∧ finsetSumDef_61 P B C σ L = finsetSumDef_61 P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨aux_sym_1009, aux_sym_1168, aux_sym_5985, aux_sym_4399⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [finsetSumDef_61, hA]⟩
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h1 τ' hτ'
  exact ⟨a1, aux_sym_1009.trans a2, a3.trans aux_sym_1168, aux_sym_6438.trans aux_sym_5985, aux_sym_6135.trans aux_sym_4399, aux_sym_1912⟩

private theorem of_finset_lem_299 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : AuxNs343 K) (L₁ L₂ : Finset (AuxNs343 K)) (h1 : AuxNs5464 P A B C ε κ R₀ τ₁ L₁)
    (h2 : AuxNs5464 P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (aux_sym_4352 : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    AuxNs5464 P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ finsetSumDef_61 P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * finsetSumDef_61 P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * finsetSumDef_61 P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2
  have h_step_14298 : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem AuxNs343.A' hτ
  have h_step_45345 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← aux_sym_5404]; exact Finset.subset_biUnion_of_mem AuxNs343.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (h_step_14298 τ h₁ hx) (h_step_45345 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, aux_sym_10146.trans hr1.2.1, aux_sym_10046.trans hr1.2.2.1, aux_sym_4544.trans hr1.2.2.2, aux_sym_6327⟩
    · obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327⟩ := aux_sym_8407 τ hτ
      exact ⟨c1, aux_sym_4352.1.trans c2, aux_sym_10146.trans aux_sym_4352.2.1, aux_sym_10046.trans aux_sym_4352.2.2.1, aux_sym_4544.trans aux_sym_4352.2.2.2, aux_sym_6327⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, aux_sym_6691, fun τ hτ τ' hτ' _ => hd.mono (h_step_14298 τ hτ) (h_step_45345 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, aux_sym_5404, hu]
  · have h_step_48525 : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold finsetSumDef_61
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem aux_le_lem_1851 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : AuxNs343 K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.auxDef_14190 P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [aux_sym_269, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ aux_sym_61 q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (aux_sym_61 t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : aux_sym_61 q (a' - a) ≤ bound P A :=
      calc aux_sym_61 q (a' - a) ≤ ((aux_sym_61 q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem aux_eq_lem_4054 {Ω α β β' : Type} (μ : aux_sym_4778 Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.auxDef_13926 X Y = μ.auxDef_13926 X Y' := by
  unfold aux_sym_4778.auxDef_13926
  rw [aux_sym_4778.aux_eq_lem_14404 μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' h_step_22505 => by
      simp only [Prod.mk.injEq, h ω hω ω' h_step_22505], aux_sym_4778.aux_eq_lem_14404 μ h]

private theorem aux_lem_21170 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : AuxNs343 K)
    (hA : τ.A' = σ.A') (hres : aux_sym_269 P τ.n = aux_sym_269 P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.aux_sym_3103 P B C = σ.aux_sym_3103 P B C := by
  have h_step_25479 : τ.aux_decl_3 B C = σ.aux_decl_3 B C := by unfold AuxNs343.aux_decl_3; rw [hA]
  have hs : ∀ ω ∈ (σ.aux_decl_3 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [AuxNs343.aux_decl_3, aux_sym_4778.aux_sym_250] using hω
  have aux_sym_9222 : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    aux_eq_lem_4054 _ _ fun ω hω ω' h_step_22505 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' h_step_22505).1 _ (hs ω hω).1
  have aux_sym_8421 : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    aux_eq_lem_4054 _ _ fun ω hω ω' h_step_22505 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' h_step_22505).2.2 _ (hs ω hω).2.2
  have aux_sym_9739 : (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.aux_decl_3 B C).auxDef_13926 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    aux_eq_lem_4054 _ _ fun ω hω ω' h_step_22505 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' h_step_22505).1, (hs ω' h_step_22505).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold aux_sym_3103
  rw [h_step_25479, hres, aux_sym_9222, aux_sym_8421, aux_sym_9739]

private theorem aux_lem_2803 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : AuxNs343 K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.aux_sym_3103 P B C < σ.aux_sym_3103 P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', aux_sym_1882 C τ, finsetSumDef_159 P A τ)
      (#σ.A', aux_sym_1882 C σ, finsetSumDef_159 P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have aux_sym_7098 : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have aux_sym_10146 := Finset.card_le_card aux_sym_7098
  have aux_sym_7039 : aux_sym_1882 C τ ≤ aux_sym_1882 C σ := by unfold aux_sym_1882; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → finsetSumDef_159 P A τ < finsetSumDef_159 P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le aux_sym_7039 with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with h_step_47910 | ⟨q, hq, aux_sym_10764⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : aux_sym_269 P τ.n = aux_sym_269 P σ.n := by
      funext x q
      unfold aux_sym_269
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold aux_sym_1882 at heq
    have aux_sym_10280 := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have aux_sym_2639 := Finset.eq_of_subset_of_card_le aux_sym_7098 (by omega)
    refine absurd (aux_lem_21170 P B C σ τ hA hres ?_ ?_ ?_) h_step_47910.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← aux_sym_10280] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro c hc c' hc'
      refine ⟨fun h => hm h, fun h => ?_⟩
      have hx : (c, c') ∈ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc, hc'⟩, h⟩
      rw [← E2] at hx
      exact (Finset.mem_filter.1 hx).2
    · intro x hx y hy
      refine ⟨fun h => hF h, fun h => ?_⟩
      have hz : (x, y) ∈ ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, h⟩
      rw [← aux_sym_2639] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [aux_sym_10764, Function.update_self]; omega⟩

private theorem of_finset_lem_83 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : AuxNs343 K)
    (aux_sym_6589 : σ.AuxNs91 P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : AuxNs343 K).AuxNs91 P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := aux_sym_6589
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem of_finset_lem_81 (B C : Finset K) (R₀ : ℕ) (σ : AuxNs343 K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.aux_sym_10513 C a p.2 < R₀)) : σ.auxDef_5778 B C R₀ := by
  unfold auxDef_5778
  rw [aux_sym_4778.sum_eq_of_finset_lem_144, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem of_finset_lem_200 (B C : Finset K) (R₀ : ℕ) (σ : AuxNs343 K) :
    ({ σ with A' := σ.aux_sym_8494 B C R₀ } : AuxNs343 K).auxDef_5778 B C R₀ := by
  refine of_finset_lem_81 B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem of_finset_lem_66 (B C : Finset K) (R₀ : ℕ) (σ : AuxNs343 K) (h : σ.A' ⊆ σ.aux_sym_8494 B C R₀) :
    σ.auxDef_5778 B C R₀ :=
  of_finset_lem_81 B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem log_le_of_finset_lem_6 (hE : logDef_2) {α β : Type} (B C : Finset K) (σ : AuxNs343 K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (h_step_12408 : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.aux_decl_3 B C).auxDef_13926 X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (aux_sym_4778.aux_sym_250 (D ×ˢ B ×ˢ C)).auxDef_13926 X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (aux_sym_4778.aux_sym_250 ((σ.A' \ D) ×ˢ B ×ˢ C)).auxDef_13926 X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (aux_sym_4778.aux_sym_250 ((σ.A' \ D) ×ˢ B ×ˢ C)).auxDef_13926 X Y ≤
        (σ.aux_decl_3 B C).auxDef_13926 X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have aux_sym_9449 : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact h_step_12408.product (hB.product hC)
  have h_step_37854 : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have aux_sym_9176 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have aux_sym_2720 := aux_sym_4778.of_finset_lem_257 (aux_sym_9449.mono ht)
  have split := aux_sym_4778.mem_of_finset_lem_11 _ _ X Y ht aux_sym_9449 hu0
  rw [p1, p2, hs] at split
  have h1 := aux_sym_4778.log_le_lem_450 hE _ aux_sym_2720 (aux_sym_9449.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (aux_sym_4778.aux_sym_250 (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) aux_sym_2720).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (aux_sym_4778.aux_sym_250 (D ×ˢ B ×ˢ C)) X Y X (aux_sym_4778.of_finset_lem_257 aux_sym_9449)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (aux_sym_4778.aux_sym_250 (σ.A' ×ˢ B ×ˢ C)).auxDef_13926 X Y ≤ _ ∧ _ ≤ (aux_sym_4778.aux_sym_250 (σ.A' ×ˢ B ×ˢ C)).auxDef_13926 X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem aux_le_lem_4834 (hE : logDef_2) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : AuxNs343 K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (h_step_12408 : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.aux_sym_7170 P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : AuxNs343 K).aux_sym_7170 P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : AuxNs343 K).aux_sym_7170 P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : AuxNs343 K).aux_sym_3103 P B C ≤ σ.aux_sym_3103 P B C := by
  obtain ⟨a1, -⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, aux_sym_269 P σ.n ω.1))
  obtain ⟨a2, -⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, aux_sym_8407⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.1) (fun ω => aux_sym_269 P σ.n ω.1)
  obtain ⟨-, aux_sym_6691⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.2.1) (fun ω => aux_sym_269 P σ.n ω.2.1)
  obtain ⟨-, aux_sym_5404⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, aux_sym_9087⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, aux_sym_7089⟩ := log_le_of_finset_lem_6 hE B C σ D hD hD0 h_step_12408 hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [aux_sym_7170, aux_decl_3] at *; linarith
  · simp only [aux_sym_3103, aux_decl_3, mul_add] at *; linarith

end AuxNs343

open AuxNs343 in
private theorem log_le_of_number_field_finset_lem_3 (hE : logDef_2) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : AuxNs343 K) (aux_sym_6589 : σ.AuxNs91 P A C) :
    ∃ L, AuxNs5464 P A B C ε κ R₀ σ L ∧
      σ.aux_sym_7170 P B C - ε * σ.aux_sym_3103 P B C - 4 * Real.log 2 / κ ≤ finsetSumDef_61 P B C σ L := by
  induction σ using (InvImage.wf (fun σ : AuxNs343 K => (#σ.A', aux_sym_1882 C σ, finsetSumDef_159 P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.auxDef_8551 P A B C ε κ R₀ ∨ σ.auxDef_14190 P ∨ σ.auxDef_5778 B C R₀
  · obtain ⟨h1, h2⟩ := eq_of_finset_lem_182 P A B C ε κ R₀ σ aux_sym_6589 hk
    refine ⟨{σ}, h1, ?_⟩
    have := le_of_finset_lem_52 hE P σ aux_sym_6589.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, h_step_49761, hXD⟩ : ¬ σ.auxDef_8551 P A B C ε κ R₀ ∧ ¬ σ.auxDef_14190 P ∧ ¬ σ.auxDef_5778 B C R₀ := by tauto
  have hle := aux_le_lem_1851 P A σ aux_sym_6589.1 h_step_49761
  have h_step_16059 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' := by
    by_contra h
    push Not at h
    exact h_step_49761 fun a ha a' ha' he => by_contra fun aux_sym_8036 => h a ha a' ha' aux_sym_8036 he
  by_cases h_step_43605 : ∃ τ₁ τ₂, auxDef_2616 P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, aux_sym_3543, hd, hu, hr⟩, hl, hp⟩ := h_step_43605
    have hr1 := hr τ₁ (by simp)
    have aux_sym_4352 := hr τ₂ (by simp)
    have h_step_41279 : (0 : ℝ) < #σ.A' := by exact_mod_cast aux_sym_6589.2.1.card_pos
    rcases aux_sym_3543 with h_step_1831 | aux_sym_3543
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h_step_1831, Finset.union_empty]
      have hlt := aux_lem_2803 P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [aux_sym_181, hA1, h_step_1831, h_step_41279.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := eq_of_finset_lem_173    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [aux_sym_181, hA1, h_step_1831, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self h_step_41279.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := aux_sym_3543.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have aux_sym_4074 : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card aux_sym_4074)) aux_sym_3543
      obtain ⟨h, hsum⟩ := of_finset_lem_299 P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 aux_sym_4352 hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have h_step_39682 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_step_41279.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold aux_sym_181 at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have h_step_21078 : κ / 2 * #σ.A' ≤ #(σ.aux_sym_8494 B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨aux_sym_6589, h_step_16059, h, fun τ₁ τ₂ hc => h_step_43605 ⟨τ₁, τ₂, hc⟩⟩
    have h_step_41279 : (0 : ℝ) < #σ.A' := by exact_mod_cast aux_sym_6589.2.1.card_pos
    have h_step_24856 : σ.aux_sym_8494 B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.aux_sym_8494 B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.aux_sym_8494 B C R₀) := lt_of_lt_of_le (by positivity) h_step_21078
      exact_mod_cast this
    have h_step_12408 : (σ.A' \ σ.aux_sym_8494 B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (of_finset_lem_66 B C R₀ σ h)
    have h_step_50115 := of_finset_lem_83 P A C σ aux_sym_6589 _ h_step_24856 hD0
    have h_step_51284 := of_finset_lem_83 P A C σ aux_sym_6589 _ Finset.sdiff_subset h_step_12408
    obtain ⟨aux_sym_7671, h_step_36402, h_step_53201⟩ := ih { σ with A' := σ.A' \ σ.aux_sym_8494 B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset h_step_24856 hD0))) h_step_51284
    obtain ⟨hs1, aux_sym_4074⟩ := eq_of_finset_lem_182 P A B C ε κ R₀ _ h_step_50115 (Or.inr (Or.inr (of_finset_lem_200 B C R₀ σ)))
    obtain ⟨h, hsum⟩ := of_finset_lem_299 P A B C ε κ R₀ σ _ _ _ aux_sym_7671 hs1 h_step_36402
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset h_step_24856) hD0 h_step_12408
    refine ⟨_, h, ?_⟩
    rw [hsum, aux_sym_4074]
    obtain ⟨hc1, aux_sym_514⟩ := aux_le_lem_4834 hE P B C σ _ h_step_24856 hD0 h_step_12408 hB hC
    have h_step_40546 : (0 : ℝ) ≤ #(σ.A' \ σ.aux_sym_8494 B C R₀) / #σ.A' := by positivity
    have h_step_39682 : (#(σ.aux_sym_8494 B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.aux_sym_8494 B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq h_step_41279.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card h_step_24856]
    have h_step_5827 : κ / 2 ≤ (#(σ.aux_sym_8494 B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ h_step_41279]; exact h_step_21078
    have h_step_47666 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.aux_sym_8494 B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_step_5827 (by positivity)
    have h_step_25343 := le_of_finset_lem_52 hE P ({ σ with A' := σ.A' \ σ.aux_sym_8494 B C R₀ } : AuxNs343 K) h_step_12408 hB hC
    nlinarith [mul_le_mul_of_nonneg_left h_step_53201 h_step_40546, mul_le_mul_of_nonneg_left aux_sym_514 hε.le]

theorem aux_sym_1407 : numberFieldLogFinsetDef_2 := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ aux_sym_6589
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := log_le_of_number_field_finset_lem_3 hE ε κ R₀ P A B C hε hκ hB hC σ₀ aux_sym_6589
  exact ⟨L, h1, h2, h3, h4⟩

end AuxNs3019.AuxNs6261
