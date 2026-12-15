module
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section

namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain
open scoped Classical

namespace CoreArithmeticNs1810
variable {Ω α β γ : Type}

private theorem log_sum_mem_lem_42 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) :
    μ.artinGaloisDef_934 X = ∑ ω ∈ μ.supp, -(μ.w ω * Real.log (μ.normDef_24 fun ω' => X ω' = X ω)) := by
  unfold artinGaloisDef_934
  refine Finset.sum_image' _ fun ω _ => ?_
  have h : ∀ j ∈ μ.supp.filter (fun j => X j = X ω),
      -(μ.w j * Real.log (μ.normDef_24 fun ω' => X ω' = X j)) =
        -(μ.w j * Real.log (μ.normDef_24 fun ω' => X ω' = X ω)) := by
    intro j hj; rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib, ← Finset.sum_mul]
  simp only [Real.negMulLog, normDef_24, neg_mul]

private theorem abelian_heights_eq_lem_2800 (μ : CoreArithmeticNs1810 Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, X ω' = X ω ↔ Y ω' = Y ω) : μ.artinGaloisDef_934 X = μ.artinGaloisDef_934 Y := by
  rw [log_sum_mem_lem_42, log_sum_mem_lem_42]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have : (μ.normDef_24 fun ω' => X ω' = X ω) = μ.normDef_24 fun ω' => Y ω' = Y ω := by
    unfold normDef_24; rw [Finset.filter_congr fun ω' h_step_hyp_25444 => h ω hω ω' h_step_hyp_25444]
  rw [this]

private theorem combinatorics_graph_eq_lem_4428 (s : Finset Ω) (E : Ω → Prop) :
    (ncard_eq_lem s).normDef_24 E = (#(s.filter E) : ℝ) / #s := by
  simp [normDef_24, ncard_eq_lem, div_eq_mul_inv]

private theorem abelian_heights_ne_zero_lem_274 {s : Finset Ω} (hs : s.Nonempty) : (ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => by simp [ncard_eq_lem], ?_⟩
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  simp [ncard_eq_lem]; field_simp

private theorem core_arithmetic_eq_of_sum_lem_36 (s u : Finset Ω) (Z : Ω → α) (hu : u ⊆ s) (hu0 : u.Nonempty)
    (IsConvexMeasureExistsPred82 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ u ↔ ω ∈ u)) :
    ∑ ω ∈ u, -((ncard_eq_lem s).w ω * Real.log ((ncard_eq_lem s).normDef_24 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) + (#u / #s : ℝ) * (ncard_eq_lem u).artinGaloisDef_934 Z := by
  have hs : (0:ℝ) < #s := by exact_mod_cast (hu0.mono hu).card_pos
  have hu' : (0:ℝ) < #u := by exact_mod_cast hu0.card_pos
  rw [log_sum_mem_lem_42, Finset.mul_sum]
  have key : ∀ ω ∈ u, -((ncard_eq_lem s).w ω * Real.log ((ncard_eq_lem s).normDef_24 fun ω' => Z ω' = Z ω)) =
      negMulLog (#u / #s) / #u +
        (#u / #s : ℝ) * -((ncard_eq_lem u).w ω * Real.log ((ncard_eq_lem u).normDef_24 fun ω' => Z ω' = Z ω)) := by
    intro ω hω
    have hf : s.filter (fun ω' => Z ω' = Z ω) = u.filter (fun ω' => Z ω' = Z ω) := by
      ext ω'; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(IsConvexMeasureExistsPred82 ω (hu hω) ω' h1 h2).2 hω, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨hu h1, h2⟩
    have hc : (0:ℝ) < #(u.filter fun ω' => Z ω' = Z ω) := by
      exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [hω]⟩
    rw [combinatorics_graph_eq_lem_4428, combinatorics_graph_eq_lem_4428, hf]
    have : (#(u.filter fun ω' => Z ω' = Z ω) / #s : ℝ) =
        (#u / #s) * (#(u.filter fun ω' => Z ω' = Z ω) / #u) := by field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    simp only [ncard_eq_lem, Real.negMulLog]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  rfl

private theorem abelian_heights_eq_lem_2562 [DecidableEq Ω] (s t : Finset Ω) (Z : Ω → α) (ht : t ⊆ s) (matrix_linear_exists_lem_1318 : t.Nonempty)
    (hu0 : (s \ t).Nonempty) (IsConvexMeasureExistsPred82 : ∀ ω ∈ s, ∀ ω' ∈ s, Z ω' = Z ω → (ω' ∈ t ↔ ω ∈ t)) :
    (ncard_eq_lem s).artinGaloisDef_934 Z = negMulLog (#t / #s) + negMulLog (#(s \ t) / #s) +
      (#t / #s : ℝ) * (ncard_eq_lem t).artinGaloisDef_934 Z + (#(s \ t) / #s : ℝ) * (ncard_eq_lem (s \ t)).artinGaloisDef_934 Z := by
  have h1 := core_arithmetic_eq_of_sum_lem_36 s t Z ht matrix_linear_exists_lem_1318 IsConvexMeasureExistsPred82
  have h2 := core_arithmetic_eq_of_sum_lem_36 s (s \ t) Z Finset.sdiff_subset hu0 (fun ω hω ω' h_step_hyp_25444 he => by
    simp only [Finset.mem_sdiff, hω, h_step_hyp_25444, true_and]; exact not_congr (IsConvexMeasureExistsPred82 ω hω ω' h_step_hyp_25444 he))
  rw [log_sum_mem_lem_42]
  change ∑ ω ∈ s, _ = _
  rw [← Finset.sum_sdiff ht, h1, h2]
  ring

private theorem abelian_heights_mem_lem_2 [DecidableEq Ω] (s t : Finset Ω) (X : Ω → α) (Y : Ω → β) (ht : t ⊆ s)
    (matrix_linear_exists_lem_1318 : t.Nonempty) (hu0 : (s \ t).Nonempty) :
    (ncard_eq_lem s).abelianHeightsDef_846 X (fun ω => (Y ω, ω ∈ t)) =
      (#t / #s : ℝ) * (ncard_eq_lem t).abelianHeightsDef_846 X Y + (#(s \ t) / #s : ℝ) * (ncard_eq_lem (s \ t)).abelianHeightsDef_846 X Y := by
  have d1 : ∀ ω ∈ s, ∀ ω' ∈ s, (X ω', (Y ω', ω' ∈ t)) = (X ω, (Y ω, ω ∈ t)) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2.2) h)
  have d2 : ∀ ω ∈ s, ∀ ω' ∈ s, (Y ω', ω' ∈ t) = (Y ω, ω ∈ t) → (ω' ∈ t ↔ ω ∈ t) :=
    fun _ _ _ _ h => Iff.of_eq (congrArg (fun p => p.2) h)
  unfold abelianHeightsDef_846
  rw [abelian_heights_eq_lem_2562 s t _ ht matrix_linear_exists_lem_1318 hu0 d1, abelian_heights_eq_lem_2562 s t _ ht matrix_linear_exists_lem_1318 hu0 d2]
  have e1 : (ncard_eq_lem t).artinGaloisDef_934 (fun ω => (X ω, (Y ω, ω ∈ t))) = (ncard_eq_lem t).artinGaloisDef_934 (fun ω => (X ω, Y ω)) :=
    abelian_heights_eq_lem_2800 _ fun ω hω ω' h_step_hyp_25444 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_step_hyp_25444
      simp [Prod.ext_iff, h1, h2]
  have e2 : (ncard_eq_lem t).artinGaloisDef_934 (fun ω => (Y ω, ω ∈ t)) = (ncard_eq_lem t).artinGaloisDef_934 Y :=
    abelian_heights_eq_lem_2800 _ fun ω hω ω' h_step_hyp_25444 => by
      have h1 : ω ∈ t := hω; have h2 : ω' ∈ t := h_step_hyp_25444
      simp [Prod.ext_iff, h1, h2]
  have matrix_linear_eq_lem_9940 : (ncard_eq_lem (s \ t)).artinGaloisDef_934 (fun ω => (X ω, (Y ω, ω ∈ t))) =
      (ncard_eq_lem (s \ t)).artinGaloisDef_934 (fun ω => (X ω, Y ω)) :=
    abelian_heights_eq_lem_2800 _ fun ω hω ω' h_step_hyp_25444 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_step_hyp_25444).2
      simp [Prod.ext_iff, h1, h2]
  have matrix_linear_eq_lem_662 : (ncard_eq_lem (s \ t)).artinGaloisDef_934 (fun ω => (Y ω, ω ∈ t)) = (ncard_eq_lem (s \ t)).artinGaloisDef_934 Y :=
    abelian_heights_eq_lem_2800 _ fun ω hω ω' h_step_hyp_25444 => by
      have h1 : ω ∉ t := (Finset.mem_sdiff.1 hω).2; have h2 : ω' ∉ t := (Finset.mem_sdiff.1 h_step_hyp_25444).2
      simp [Prod.ext_iff, h1, h2]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]; ring

private theorem log_le_lem_858 (hE : IsLogEqZeroPred) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20)
    (coeff_ne_zero_of_val_lem : μ.supp.Nonempty) (X : Ω → α) (Y : Ω → β) (b : Ω → Prop) :
    μ.abelianHeightsDef_846 X Y ≤ Real.log 2 + μ.abelianHeightsDef_846 X (fun ω => (Y ω, b ω)) := by
  have hA := (hE μ X Y b hμ).2.2.2.2.2
  have hB := (hE μ b Y X hμ).2.2.2.2.2
  have h0 := (hE μ b (fun ω => (Y ω, X ω)) X hμ).1
  have h1 := (hE μ b Y X hμ).2.1
  have h2 := (hE μ b Y X hμ).2.2.1
  have h_step_hyp_14074 : μ.abelianHeightsDef_846 (fun ω => (X ω, b ω)) Y = μ.abelianHeightsDef_846 (fun ω => (b ω, X ω)) Y := by
    unfold abelianHeightsDef_846
    rw [abelian_heights_eq_lem_2800 μ (X := fun ω => ((X ω, b ω), Y ω)) (Y := fun ω => ((b ω, X ω), Y ω))
      fun _ _ _ _ => by simp only [Prod.ext_iff]; tauto]
  have h3 : μ.artinGaloisDef_934 b ≤ Real.log 2 := h2.trans (by
    have hp := (coeff_ne_zero_of_val_lem.image b).card_pos
    have hl := Finset.card_le_univ (μ.supp.image b)
    rw [Fintype.card_prop] at hl
    apply Real.log_le_log
    · norm_cast; convert hp
    · norm_cast; convert hl)
  rw [h_step_hyp_14074, hB] at hA
  linarith

private theorem sum_mem_lem_1898 (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    #((s ×ˢ t).filter p) = ∑ a ∈ s, #(t.filter fun y => p (a, y)) := by
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

end CoreArithmeticNs1810

namespace MatrixLinearStateNs
variable {K : Type} [Field K] [NumberField K]

private def MatrixLinearNs2264 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : MatrixLinearStateNs K) (L : Finset (MatrixLinearStateNs K)) : Prop :=
  (∀ τ ∈ L, τ.CoreArithmeticModelNs P A C ∧ σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F ∧
      (τ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ ∨ τ.IsAbelianHeightsMemPred8 P ∨ τ.IsAbelianHeightsLePred50 B C R₀)) ∧
    (L : Set (MatrixLinearStateNs K)).PairwiseDisjoint MatrixLinearStateNs.A' ∧ L.biUnion MatrixLinearStateNs.A' = σ.A'

private def primeSpectrumDef_42 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : MatrixLinearStateNs K)
    (L : Finset (MatrixLinearStateNs K)) : ℝ :=
  ∑ τ ∈ L, (#τ.A' / #σ.A' : ℝ) * τ.IsLogPrimeEqPred P B C

private def bound (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) : ℤ :=
  ((P ×ˢ A ×ˢ A).sup fun t => (nat_deg_exists_lem t.1 (t.2.2 - t.2.1)).toNat : ℕ)

private def absDef_100 (C : Finset K) (σ : MatrixLinearStateNs K) : ℕ :=
  #((σ.A' ×ˢ σ.A').filter fun p => σ.lam.r p.1 p.2) + #((C ×ˢ C).filter fun p => σ.mu.r p.1 p.2) +
    #(((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter fun p => σ.F.r p.1 p.2)

private def IsPrimeSpectrumSumPrimeSpectrumLePred (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : MatrixLinearStateNs K) : ℕ :=
  ∑ q ∈ P, (bound P A + 1 - σ.n q).toNat

private theorem abelian_heights_le_of_prime_spectrum_lem_8 (hE : IsLogEqZeroPred) (P : Finset (HeightOneSpectrum (𝓞 K))) {B C : Finset K}
    (σ : MatrixLinearStateNs K) (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) : 0 ≤ σ.tensorLiouvilleDef_76 P B C := by
  have hμ : (σ.schemes_curves_eq_lem_2 B C).IsSumLePred20 := CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 (hA.product (hB.product hC))
  unfold tensorLiouvilleDef_76
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    exact (hE _ _ _ (fun _ => ()) hμ).1

private theorem abelian_heights_eq_of_prime_spectrum_lem_28 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ : MatrixLinearStateNs K) (core_arithmetic_eq_lem_15176 : σ.CoreArithmeticModelNs P A C) (hk : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ ∨ σ.IsAbelianHeightsMemPred8 P ∨ σ.IsAbelianHeightsLePred50 B C R₀) :
    MatrixLinearNs2264 P A B C ε κ R₀ σ {σ} ∧ primeSpectrumDef_42 P B C σ {σ} = σ.IsLogPrimeEqPred P B C := by
  refine ⟨⟨fun τ hτ => ?_, by simp, by simp⟩, ?_⟩
  · rw [Finset.mem_singleton] at hτ
    subst hτ
    exact ⟨core_arithmetic_eq_lem_15176, le_rfl, le_rfl, le_rfl, le_rfl, hk⟩
  · have : (0 : ℝ) < #σ.A' := by exact_mod_cast core_arithmetic_eq_lem_15176.2.1.card_pos
    simp [primeSpectrumDef_42, this.ne']

private theorem abelian_heights_eq_of_prime_spectrum_lem_24 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ : MatrixLinearStateNs K) (L : Finset (MatrixLinearStateNs K)) (hL : MatrixLinearNs2264 P A B C ε κ R₀ τ L) (hA : τ.A' = σ.A')
    (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F) :
    MatrixLinearNs2264 P A B C ε κ R₀ σ L ∧ primeSpectrumDef_42 P B C σ L = primeSpectrumDef_42 P B C τ L := by
  obtain ⟨h1, h2, h3⟩ := hL
  obtain ⟨combinatoricsGraphDef_88, matrix_linear_iff_lem_120, core_arithmetic_eq_lem_13686, prod_eq_of_mvpoly_poly_lem_28⟩ := hr
  refine ⟨⟨fun τ' hτ' => ?_, h2, h3.trans hA⟩, by simp only [primeSpectrumDef_42, hA]⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := h1 τ' hτ'
  exact ⟨a1, combinatoricsGraphDef_88.trans a2, a3.trans matrix_linear_iff_lem_120, polynomial_rings_le_lem_1128.trans core_arithmetic_eq_lem_13686, polynomial_rings_le_lem_1056.trans prod_eq_of_mvpoly_poly_lem_28, polynomial_rings_exists_lem_148⟩

private theorem abelian_heights_prop_of_prime_spectrum_disjoint_lem (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (ε κ : ℝ) (R₀ : ℕ)
    (σ τ₁ τ₂ : MatrixLinearStateNs K) (L₁ L₂ : Finset (MatrixLinearStateNs K)) (h1 : MatrixLinearNs2264 P A B C ε κ R₀ τ₁ L₁)
    (h2 : MatrixLinearNs2264 P A B C ε κ R₀ τ₂ L₂) (hr1 : σ.n ≤ τ₁.n ∧ τ₁.lam ≤ σ.lam ∧ τ₁.mu ≤ σ.mu ∧ τ₁.F ≤ σ.F)
    (norm_le_lem_480 : σ.n ≤ τ₂.n ∧ τ₂.lam ≤ σ.lam ∧ τ₂.mu ≤ σ.mu ∧ τ₂.F ≤ σ.F) (hd : Disjoint τ₁.A' τ₂.A')
    (hu : τ₁.A' ∪ τ₂.A' = σ.A') (hn1 : τ₁.A'.Nonempty) (hn2 : τ₂.A'.Nonempty) :
    MatrixLinearNs2264 P A B C ε κ R₀ σ (L₁ ∪ L₂) ∧ primeSpectrumDef_42 P B C σ (L₁ ∪ L₂) =
      (#τ₁.A' / #σ.A' : ℝ) * primeSpectrumDef_42 P B C τ₁ L₁ + (#τ₂.A' / #σ.A' : ℝ) * primeSpectrumDef_42 P B C τ₂ L₂ := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h2
  have h_subset_hyp_82 : ∀ τ ∈ L₁, τ.A' ⊆ τ₁.A' := fun τ hτ => by
    rw [← a3]; exact Finset.subset_biUnion_of_mem MatrixLinearStateNs.A' hτ
  have h_step_hyp_51202 : ∀ τ ∈ L₂, τ.A' ⊆ τ₂.A' := fun τ hτ => by
    rw [← polynomial_rings_eq_lem_3516]; exact Finset.subset_biUnion_of_mem MatrixLinearStateNs.A' hτ
  have hdisj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]
    intro τ h₁ h₂
    obtain ⟨x, hx⟩ := (a1 τ h₁).1.2.1
    exact Finset.disjoint_left.1 hd (h_subset_hyp_82 τ h₁ hx) (h_step_hyp_51202 τ h₂ hx)
  refine ⟨⟨fun τ hτ => ?_, ?_, ?_⟩, ?_⟩
  · rcases Finset.mem_union.1 hτ with hτ | hτ
    · obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := a1 τ hτ
      exact ⟨c1, hr1.1.trans c2, matrix_linear_eq_lem_12938.trans hr1.2.1, combinatoricsGraphDef_634.trans hr1.2.2.1, combinatoricsGraphDef_290.trans hr1.2.2.2, polynomial_rings_prop_lem_1164⟩
    · obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := mvpoly_poly_eq_lem_1986 τ hτ
      exact ⟨c1, norm_le_lem_480.1.trans c2, matrix_linear_eq_lem_12938.trans norm_le_lem_480.2.1, combinatoricsGraphDef_634.trans norm_le_lem_480.2.2.1, combinatoricsGraphDef_290.trans norm_le_lem_480.2.2.2, polynomial_rings_prop_lem_1164⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨a2, polynomial_rings_eq_lem_4406, fun τ hτ τ' hτ' _ => hd.mono (h_subset_hyp_82 τ hτ) (h_step_hyp_51202 τ' hτ')⟩
  · rw [Finset.union_biUnion, a3, polynomial_rings_eq_lem_3516, hu]
  · have h_eq_hyp_8490 : (0 : ℝ) < #τ₁.A' := by exact_mod_cast hn1.card_pos
    have h2' : (0 : ℝ) < #τ₂.A' := by exact_mod_cast hn2.card_pos
    have hσ : (0 : ℝ) < #σ.A' := by
      rw [← hu]; exact_mod_cast (hn1.mono  Finset.subset_union_left).card_pos
    unfold primeSpectrumDef_42
    rw [Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr    rfl fun τ _ => ?_ <;> field_simp

private theorem computable_le_lem_8 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) (σ : MatrixLinearStateNs K)
    (hA : σ.A' ⊆ A) (h : ¬ σ.IsAbelianHeightsMemPred8 P) : ∀ q ∈ P, σ.n q ≤ bound P A := by
  intro q hq
  by_contra hlt
  push Not at hlt
  apply h
  intro a ha a' ha' he
  have h1 := congrFun he q
  simp only [combinatoricsGraphDef_30, hq, ite_true] at h1
  have h2 : a' ∈ {y : K | y = a ∨ σ.n q ≤ nat_deg_exists_lem q (y - a)} := by rw [h1]; exact Or.inl rfl
  rcases h2 with h2 | h2
  · exact h2.symm
  · exfalso
    have hm : (q, a, a') ∈ P ×ˢ A ×ˢ A := by simp [hq, hA ha, hA ha']
    have := Finset.le_sup (f := fun t : HeightOneSpectrum (𝓞 K) × K × K => (nat_deg_exists_lem t.1 (t.2.2 - t.2.1)).toNat) hm
    have h3 : nat_deg_exists_lem q (a' - a) ≤ bound P A :=
      calc nat_deg_exists_lem q (a' - a) ≤ ((nat_deg_exists_lem q (a' - a)).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ _ := by unfold bound; exact_mod_cast this
    omega

private theorem abelian_heights_eq_lem_774 {Ω α β β' : Type} (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) {Y : Ω → β} {Y' : Ω → β'}
    (h : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω' = Y ω ↔ Y' ω' = Y' ω) : μ.abelianHeightsDef_846 X Y = μ.abelianHeightsDef_846 X Y' := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  rw [CoreArithmeticNs1810.abelian_heights_eq_lem_2800 μ (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, Y' ω)) fun ω hω ω' h_step_hyp_25444 => by
      simp only [Prod.mk.injEq, h ω hω ω' h_step_hyp_25444], CoreArithmeticNs1810.abelian_heights_eq_lem_2800 μ h]

private theorem matrix_linear_prop_lem_1562 (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ τ : MatrixLinearStateNs K)
    (hA : τ.A' = σ.A') (hres : combinatoricsGraphDef_30 P τ.n = combinatoricsGraphDef_30 P σ.n)
    (hl : ∀ a ∈ σ.A', ∀ a' ∈ σ.A', τ.lam.r a a' ↔ σ.lam.r a a')
    (hm : ∀ c ∈ C, ∀ c' ∈ C, τ.mu.r c c' ↔ σ.mu.r c c')
    (hF : ∀ x ∈ σ.A' ×ˢ C, ∀ y ∈ σ.A' ×ˢ C, τ.F.r x y ↔ σ.F.r x y) : τ.tensorLiouvilleDef_76 P B C = σ.tensorLiouvilleDef_76 P B C := by
  have h_step_hyp_28838 : τ.schemes_curves_eq_lem_2 B C = σ.schemes_curves_eq_lem_2 B C := by unfold MatrixLinearStateNs.schemes_curves_eq_lem_2; rw [hA]
  have hs : ∀ ω ∈ (σ.schemes_curves_eq_lem_2 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem] using hω
  have matrix_linear_le_lem_2088 : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk τ.lam ω.1) =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) :=
    abelian_heights_eq_lem_774 _ _ fun ω hω ω' h_step_hyp_25444 => by
      rw [Quotient.eq, Quotient.eq]; exact hl _ (hs ω' h_step_hyp_25444).1 _ (hs ω hω).1
  have matrix_linear_lt_lem_352 : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk τ.mu ω.2.2) =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) :=
    abelian_heights_eq_lem_774 _ _ fun ω hω ω' h_step_hyp_25444 => by
      rw [Quotient.eq, Quotient.eq]; exact hm _ (hs ω' h_step_hyp_25444).2.2 _ (hs ω hω).2.2
  have matrix_linear_eq_lem_12402 : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk τ.F (ω.1, ω.2.2)) =
      (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
    abelian_heights_eq_lem_774 _ _ fun ω hω ω' h_step_hyp_25444 => by
      rw [Quotient.eq, Quotient.eq]
      exact hF (ω'.1, ω'.2.2) (Finset.mem_product.2 ⟨(hs ω' h_step_hyp_25444).1, (hs ω' h_step_hyp_25444).2.2⟩) (ω.1, ω.2.2)
        (Finset.mem_product.2 ⟨(hs ω hω).1, (hs ω hω).2.2⟩)
  unfold tensorLiouvilleDef_76
  rw [h_step_hyp_28838, hres, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402]

private theorem abs_iff_lem_22 (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ τ : MatrixLinearStateNs K)
    (hA : τ.A' = σ.A') (hr : σ.n ≤ τ.n ∧ τ.lam ≤ σ.lam ∧ τ.mu ≤ σ.mu ∧ τ.F ≤ σ.F)
    (hle : ∀ q ∈ P, σ.n q ≤ bound P A)
    (h : τ.tensorLiouvilleDef_76 P B C < σ.tensorLiouvilleDef_76 P B C ∨ ∃ q ∈ P, τ.n = Function.update σ.n q (σ.n q + 1)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (#τ.A', absDef_100 C τ, IsPrimeSpectrumSumPrimeSpectrumLePred P A τ)
      (#σ.A', absDef_100 C σ, IsPrimeSpectrumSumPrimeSpectrumLePred P A σ) := by
  obtain ⟨hn, hl, hm, hF⟩ := hr
  have s1 : (τ.A' ×ˢ τ.A').filter (fun p => τ.lam.r p.1 p.2) ⊆
      (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hl hx.2⟩
  have s2 : (C ×ˢ C).filter (fun p => τ.mu.r p.1 p.2) ⊆ (C ×ˢ C).filter (fun p => σ.mu.r p.1 p.2) := by
    intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hm hx.2⟩
  have witt_subspace_eq_lem_2272 : ((τ.A' ×ˢ C) ×ˢ (τ.A' ×ˢ C)).filter (fun p => τ.F.r p.1 p.2) ⊆
      ((σ.A' ×ˢ C) ×ˢ (σ.A' ×ˢ C)).filter (fun p => σ.F.r p.1 p.2) := by
    rw [hA]; intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hF hx.2⟩
  have c1 := Finset.card_le_card s1
  have c2 := Finset.card_le_card s2
  have matrix_linear_eq_lem_12938 := Finset.card_le_card witt_subspace_eq_lem_2272
  have matrix_linear_eq_lem_8968 : absDef_100 C τ ≤ absDef_100 C σ := by unfold absDef_100; omega
  have hnl : ∀ q ∈ P, (bound P A + 1 - τ.n q).toNat ≤ (bound P A + 1 - σ.n q).toNat :=
    fun q _ => by have : σ.n q ≤ τ.n q := hn q; omega
  have hstrict : (∃ q ∈ P, σ.n q < τ.n q) → IsPrimeSpectrumSumPrimeSpectrumLePred P A τ < IsPrimeSpectrumSumPrimeSpectrumLePred P A σ := by
    rintro ⟨q, hq, hlt⟩
    exact Finset.sum_lt_sum hnl ⟨q, hq, by have := hle q hq; omega⟩
  rw [hA]
  rcases lt_or_eq_of_le matrix_linear_eq_lem_8968 with hlt | heq
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ hlt)
  rw [heq]
  refine Prod.Lex.right _ (Prod.Lex.right _ (hstrict ?_))
  rcases h with h_eq_hyp_8346 | ⟨q, hq, mvpoly_poly_ideal_exists_lem_42⟩
  · by_contra hno
    push Not at hno
    have hneq : ∀ q ∈ P, τ.n q = σ.n q := fun q hq => le_antisymm (hno q hq) (hn q)
    have hres : combinatoricsGraphDef_30 P τ.n = combinatoricsGraphDef_30 P σ.n := by
      funext x q
      unfold combinatoricsGraphDef_30
      split_ifs with hq
      · rw [hneq q hq]
      · rfl
    unfold absDef_100 at heq
    have CoreArithmeticNs3744 := Finset.eq_of_subset_of_card_le s1 (by omega)
    have E2 := Finset.eq_of_subset_of_card_le s2 (by omega)
    have PolynomialRingsNs606 := Finset.eq_of_subset_of_card_le witt_subspace_eq_lem_2272 (by omega)
    refine absurd (matrix_linear_prop_lem_1562 P B C σ τ hA hres ?_ ?_ ?_) h_eq_hyp_8346.ne
    · intro a ha a' ha'
      refine ⟨fun h => hl h, fun h => ?_⟩
      have hx : (a, a') ∈ (σ.A' ×ˢ σ.A').filter (fun p => σ.lam.r p.1 p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha'⟩, h⟩
      rw [← CoreArithmeticNs3744] at hx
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
      rw [← PolynomialRingsNs606] at hz
      exact (Finset.mem_filter.1 hz).2
  · exact ⟨q, hq, by rw [mvpoly_poly_ideal_exists_lem_42, Function.update_self]; omega⟩

private theorem abelian_heights_prop_of_prime_spectrum_lem_12 (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (σ : MatrixLinearStateNs K)
    (core_arithmetic_eq_lem_15176 : σ.CoreArithmeticModelNs P A C) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) :
    ({ σ with A' := D } : MatrixLinearStateNs K).CoreArithmeticModelNs P A C := by
  obtain ⟨h1, -, h3, h4, h5⟩ := core_arithmetic_eq_lem_15176
  exact ⟨hD.trans h1, hD0, fun a ha a' ha' c hc c' hc' h => h3 a (hD ha) a' (hD ha') c hc c' hc' h,
    fun a ha a' ha' c hc c' hc' h h' => h4 a (hD ha) a' (hD ha') c hc c' hc' h h',
    fun a ha a' ha' c hc h => h5 a (hD ha) a' (hD ha') c hc h⟩

private theorem abelian_heights_prop_lem_166 (B C : Finset K) (R₀ : ℕ) (σ : MatrixLinearStateNs K)
    (h : ∀ a ∈ σ.A', #B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.convexMeasureDef_866 C a p.2 < R₀)) : σ.IsAbelianHeightsLePred50 B C R₀ := by
  unfold IsAbelianHeightsLePred50
  rw [CoreArithmeticNs1810.sum_mem_lem_1898, Finset.mul_sum, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum h

private theorem abelian_heights_prop_lem_392 (B C : Finset K) (R₀ : ℕ) (σ : MatrixLinearStateNs K) :
    ({ σ with A' := σ.schemes_curves_prop_lem_1272 B C R₀ } : MatrixLinearStateNs K).IsAbelianHeightsLePred50 B C R₀ := by
  refine abelian_heights_prop_lem_166 B C R₀ _ fun _ ha => ?_
  have hb := (Finset.mem_filter.1 ha).2
  refine hb.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun p hp => ?_))
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt (Finset.card_le_card fun x hx => ?_) hp.2⟩
  simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
  exact ⟨⟨Finset.filter_subset _ _ hx.1.1, hx.1.2⟩, hx.2⟩

private theorem abelian_heights_prop_lem_140 (B C : Finset K) (R₀ : ℕ) (σ : MatrixLinearStateNs K) (h : σ.A' ⊆ σ.schemes_curves_prop_lem_1272 B C R₀) :
    σ.IsAbelianHeightsLePred50 B C R₀ :=
  abelian_heights_prop_lem_166 B C R₀ σ fun _ ha => (Finset.mem_filter.1 (h ha)).2

private theorem log_le_lem_1404 (hE : IsLogEqZeroPred) {α β : Type} (B C : Finset K) (σ : MatrixLinearStateNs K) (D : Finset K)
    (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (h_step_hyp_14068 : (σ.A' \ D).Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (X : K × K × K → α) (Y : K × K × K → β) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 X Y ≤ Real.log 2 + (#D / #σ.A' : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem (D ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y +
        (#(σ.A' \ D) / #σ.A' : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem ((σ.A' \ D) ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * (CoreArithmeticNs1810.ncard_eq_lem ((σ.A' \ D) ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y ≤
        (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 X Y := by
  have hs : σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C = (σ.A' \ D) ×ˢ B ×ˢ C := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_sdiff, Finset.mem_product]; tauto
  have ht : D ×ˢ B ×ˢ C ⊆ σ.A' ×ˢ B ×ˢ C := Finset.product_subset_product_left hD
  have matrix_linear_exists_lem_1318 : (D ×ˢ B ×ˢ C).Nonempty := hD0.product (hB.product hC)
  have hu0 : (σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C).Nonempty := by rw [hs]; exact h_step_hyp_14068.product (hB.product hC)
  have h_ne_zero_hyp_1368 : (0 : ℝ) < #σ.A' := by exact_mod_cast (hD0.mono hD).card_pos
  have hB0 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have val_fld_5594 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have p1 : (#(D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #D / #σ.A' := by
    simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have p2 : (#(σ.A' ×ˢ B ×ˢ C \ D ×ˢ B ×ˢ C) / #(σ.A' ×ˢ B ×ˢ C) : ℝ) = #(σ.A' \ D) / #σ.A' := by
    rw [hs]; simp only [Finset.card_product, Nat.cast_mul]; field_simp
  have mvpoly_poly_submodule_exists_lem_6 := CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 (matrix_linear_exists_lem_1318.mono ht)
  have split := CoreArithmeticNs1810.abelian_heights_mem_lem_2 _ _ X Y ht matrix_linear_exists_lem_1318 hu0
  rw [p1, p2, hs] at split
  have h1 := CoreArithmeticNs1810.log_le_lem_858 hE _ mvpoly_poly_submodule_exists_lem_6 (matrix_linear_exists_lem_1318.mono ht) X Y (· ∈ D ×ˢ B ×ˢ C)
  have h2 := (hE (CoreArithmeticNs1810.ncard_eq_lem (σ.A' ×ˢ B ×ˢ C)) X Y (fun ω => (Y ω, ω ∈ D ×ˢ B ×ˢ C)) mvpoly_poly_submodule_exists_lem_6).2.2.2.1
    fun _ _ _ _ h => congrArg Prod.fst h
  have h3 := (hE (CoreArithmeticNs1810.ncard_eq_lem (D ×ˢ B ×ˢ C)) X Y X (CoreArithmeticNs1810.abelian_heights_ne_zero_lem_274 matrix_linear_exists_lem_1318)).1
  have h4 : (0 : ℝ) ≤ #D / #σ.A' := by positivity
  show (CoreArithmeticNs1810.ncard_eq_lem (σ.A' ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y ≤ _ ∧ _ ≤ (CoreArithmeticNs1810.ncard_eq_lem (σ.A' ×ˢ B ×ˢ C)).abelianHeightsDef_846 X Y
  rw [split] at h1 h2
  exact ⟨by linarith, by nlinarith [mul_nonneg h4 h3]⟩

private theorem core_arithmetic_le_lem_3158 (hE : IsLogEqZeroPred) (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K)
    (σ : MatrixLinearStateNs K) (D : Finset K) (hD : D ⊆ σ.A') (hD0 : D.Nonempty) (h_step_hyp_14068 : (σ.A' \ D).Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) :
    σ.IsLogPrimeEqPred P B C ≤ (#D / #σ.A' : ℝ) * ({ σ with A' := D } : MatrixLinearStateNs K).IsLogPrimeEqPred P B C +
        (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : MatrixLinearStateNs K).IsLogPrimeEqPred P B C + 2 * Real.log 2 ∧
      (#(σ.A' \ D) / #σ.A' : ℝ) * ({ σ with A' := σ.A' \ D } : MatrixLinearStateNs K).tensorLiouvilleDef_76 P B C ≤ σ.tensorLiouvilleDef_76 P B C := by
  obtain ⟨a1, -⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1))
  obtain ⟨a2, -⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
  obtain ⟨-, mvpoly_poly_eq_lem_1986⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1)
  obtain ⟨-, polynomial_rings_eq_lem_4406⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1)
  obtain ⟨-, polynomial_rings_eq_lem_3516⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1)
  obtain ⟨-, polynomial_rings_exists_lem_690⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
  obtain ⟨-, core_arithmetic_le_lem_4402⟩ := log_le_lem_1404 hE B C σ D hD hD0 h_step_hyp_14068 hB hC (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
  constructor
  · simp only [IsLogPrimeEqPred, schemes_curves_eq_lem_2] at *; linarith
  · simp only [tensorLiouvilleDef_76, schemes_curves_eq_lem_2, mul_add] at *; linarith

end MatrixLinearStateNs

open MatrixLinearStateNs in
private theorem log_exists_of_prime_spectrum_lem (hE : IsLogEqZeroPred) (ε κ : ℝ) (R₀ : ℕ) {K : Type} [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (hε : 0 < ε) (hκ : 0 < κ)
    (hB : B.Nonempty) (hC : C.Nonempty) (σ : MatrixLinearStateNs K) (core_arithmetic_eq_lem_15176 : σ.CoreArithmeticModelNs P A C) :
    ∃ L, MatrixLinearNs2264 P A B C ε κ R₀ σ L ∧
      σ.IsLogPrimeEqPred P B C - ε * σ.tensorLiouvilleDef_76 P B C - 4 * Real.log 2 / κ ≤ primeSpectrumDef_42 P B C σ L := by
  induction σ using (InvImage.wf (fun σ : MatrixLinearStateNs K => (#σ.A', absDef_100 C σ, IsPrimeSpectrumSumPrimeSpectrumLePred P A σ))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))).induction
    with
  | _ σ ih =>
  have hc0 : 0 ≤ 4 * Real.log 2 / κ := by positivity
  by_cases hk : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ ∨ σ.IsAbelianHeightsMemPred8 P ∨ σ.IsAbelianHeightsLePred50 B C R₀
  · obtain ⟨h1, h2⟩ := abelian_heights_eq_of_prime_spectrum_lem_28 P A B C ε κ R₀ σ core_arithmetic_eq_lem_15176 hk
    refine ⟨{σ}, h1, ?_⟩
    have := abelian_heights_le_of_prime_spectrum_lem_8 hE P σ core_arithmetic_eq_lem_15176.2.1 hB hC
    rw [h2]; nlinarith
  obtain ⟨hS, h_step_hyp_56208, hXD⟩ : ¬ σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ ∧ ¬ σ.IsAbelianHeightsMemPred8 P ∧ ¬ σ.IsAbelianHeightsLePred50 B C R₀ := by tauto
  have hle := computable_le_lem_8 P A σ core_arithmetic_eq_lem_15176.1 h_step_hyp_56208
  have h_step_hyp_18170 : ∃ a ∈ σ.A', ∃ a' ∈ σ.A', a ≠ a' ∧ combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' := by
    by_contra h
    push Not at h
    exact h_step_hyp_56208 fun a ha a' ha' he => by_contra fun coeff_ne_zero_of_val_lem => h a ha a' ha' coeff_ne_zero_of_val_lem he
  by_cases h_step_hyp_49282 : ∃ τ₁ τ₂, IsSubmoduleSumFinPlaceIffPred P A B C σ τ₁ τ₂ ε
  · obtain ⟨τ₁, τ₂, ⟨hv1, matrix_linear_eq_lem_4296, hd, hu, hr⟩, hl, hp⟩ := h_step_hyp_49282
    have hr1 := hr τ₁ (by simp)
    have norm_le_lem_480 := hr τ₂ (by simp)
    have h_le_hyp_11494 : (0 : ℝ) < #σ.A' := by exact_mod_cast core_arithmetic_eq_lem_15176.2.1.card_pos
    rcases matrix_linear_eq_lem_4296 with h_step_hyp_2120 | matrix_linear_eq_lem_4296
    · have hA1 : τ₁.A' = σ.A' := by rw [← hu, h_step_hyp_2120, Finset.union_empty]
      have hlt := abs_iff_lem_22 P A B C σ τ₁ hA1 hr1 hle (by
        rcases hp with hp | ⟨-, -, -, -, -, hq⟩
        · left; simpa [integrable_integral_eq_of_tendsto_lem, hA1, h_step_hyp_2120, h_le_hyp_11494.ne'] using hp
        · exact Or.inr hq)
      obtain ⟨L, hL, hm⟩ := ih τ₁ hlt hv1
      obtain ⟨hL', he⟩ := abelian_heights_eq_of_prime_spectrum_lem_24    P A B C ε κ R₀ σ τ₁ L hL hA1 hr1
      refine ⟨L, hL', ?_⟩
      rw [he]
      simp only [integrable_integral_eq_of_tendsto_lem, hA1, h_step_hyp_2120, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul, add_zero,
        div_self h_le_hyp_11494.ne', one_mul] at hl
      linarith
    · have hn1 := hv1.2.1
      have hn2 := matrix_linear_eq_lem_4296.2.1
      have hs1 : τ₁.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => by
          obtain ⟨x, hx⟩ := hn2
          exact Finset.disjoint_left.1 hd (h ▸ Finset.mem_union_right _ hx) hx⟩
      have det_eq_lem_132 : τ₂.A' ⊂ σ.A' := by
        rw [← hu]; exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => by
          obtain ⟨x, hx⟩ := hn1
          exact Finset.disjoint_right.1 hd (h ▸ Finset.mem_union_left _ hx) hx⟩
      obtain ⟨L₁, hL₁, hm₁⟩ := ih τ₁ (Prod.Lex.left _ _ (Finset.card_lt_card hs1)) hv1
      obtain ⟨L₂, hL₂, hm₂⟩ := ih τ₂ (Prod.Lex.left _ _ (Finset.card_lt_card det_eq_lem_132)) matrix_linear_eq_lem_4296
      obtain ⟨h, hsum⟩ := abelian_heights_prop_of_prime_spectrum_disjoint_lem P A B C ε κ R₀ σ τ₁ τ₂ L₁ L₂ hL₁ hL₂ hr1 norm_le_lem_480 hd hu hn1 hn2
      refine ⟨L₁ ∪ L₂, h, ?_⟩
      rw [hsum]
      have hp1 : (0 : ℝ) ≤ #τ₁.A' / #σ.A' := by positivity
      have hp2 : (0 : ℝ) ≤ #τ₂.A' / #σ.A' := by positivity
      have h_step_hyp_44948 : (#τ₁.A' / #σ.A' : ℝ) + #τ₂.A' / #σ.A' = 1 := by
        rw [← add_div, div_eq_one_iff_eq h_le_hyp_11494.ne', ← hu, Finset.card_union_of_disjoint hd, Nat.cast_add]
      unfold integrable_integral_eq_of_tendsto_lem at hl
      nlinarith [mul_le_mul_of_nonneg_left hm₁ hp1, mul_le_mul_of_nonneg_left hm₂ hp2]
  · have h_step_hyp_23802 : κ / 2 * #σ.A' ≤ #(σ.schemes_curves_prop_lem_1272 B C R₀) := by
      by_contra h
      push Not at h
      exact hS ⟨core_arithmetic_eq_lem_15176, h_step_hyp_18170, h, fun τ₁ τ₂ hc => h_step_hyp_49282 ⟨τ₁, τ₂, hc⟩⟩
    have h_le_hyp_11494 : (0 : ℝ) < #σ.A' := by exact_mod_cast core_arithmetic_eq_lem_15176.2.1.card_pos
    have h_supp_subset_hyp_10 : σ.schemes_curves_prop_lem_1272 B C R₀ ⊆ σ.A' := Finset.filter_subset _ _
    have hD0 : (σ.schemes_curves_prop_lem_1272 B C R₀).Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < #(σ.schemes_curves_prop_lem_1272 B C R₀) := lt_of_lt_of_le (by positivity) h_step_hyp_23802
      exact_mod_cast this
    have h_step_hyp_14068 : (σ.A' \ σ.schemes_curves_prop_lem_1272 B C R₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hXD (abelian_heights_prop_lem_140 B C R₀ σ h)
    have h_ideal_eq_hyp_44 := abelian_heights_prop_of_prime_spectrum_lem_12 P A C σ core_arithmetic_eq_lem_15176 _ h_supp_subset_hyp_10 hD0
    have h_mem_hyp_3984 := abelian_heights_prop_of_prime_spectrum_lem_12 P A C σ core_arithmetic_eq_lem_15176 _ Finset.sdiff_subset h_step_hyp_14068
    obtain ⟨IsSubmoduleExistsPred80, h_le_hyp_10214, h_abs_hyp_162⟩ := ih { σ with A' := σ.A' \ σ.schemes_curves_prop_lem_1272 B C R₀ }
      (Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset h_supp_subset_hyp_10 hD0))) h_mem_hyp_3984
    obtain ⟨hs1, det_eq_lem_132⟩ := abelian_heights_eq_of_prime_spectrum_lem_28 P A B C ε κ R₀ _ h_ideal_eq_hyp_44 (Or.inr (Or.inr (abelian_heights_prop_lem_392 B C R₀ σ)))
    obtain ⟨h, hsum⟩ := abelian_heights_prop_of_prime_spectrum_disjoint_lem P A B C ε κ R₀ σ _ _ _ IsSubmoduleExistsPred80 hs1 h_le_hyp_10214
      ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset h_supp_subset_hyp_10) hD0 h_step_hyp_14068
    refine ⟨_, h, ?_⟩
    rw [hsum, det_eq_lem_132]
    obtain ⟨hc1, norm_le_lem_26⟩ := core_arithmetic_le_lem_3158 hE P B C σ _ h_supp_subset_hyp_10 hD0 h_step_hyp_14068 hB hC
    have h_eq_hyp_7056 : (0 : ℝ) ≤ #(σ.A' \ σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' := by positivity
    have h_step_hyp_44948 : (#(σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' : ℝ) + #(σ.A' \ σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' = 1 := by
      rw [← add_div, div_eq_one_iff_eq h_le_hyp_11494.ne', ← Nat.cast_add, add_comm, Finset.card_sdiff_add_card_eq_card h_supp_subset_hyp_10]
    have h_nat_deg_hyp : κ / 2 ≤ (#(σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' : ℝ) := by rw [le_div_iff₀ h_le_hyp_11494]; exact h_step_hyp_23802
    have h_eq_hyp_8302 : 2 * Real.log 2 ≤ 4 * Real.log 2 / κ * (#(σ.schemes_curves_prop_lem_1272 B C R₀) / #σ.A' : ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc 2 * Real.log 2 = 4 * Real.log 2 / κ * (κ / 2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_nat_deg_hyp (by positivity)
    have h_eq_hyp_4432 := abelian_heights_le_of_prime_spectrum_lem_8 hE P ({ σ with A' := σ.A' \ σ.schemes_curves_prop_lem_1272 B C R₀ } : MatrixLinearStateNs K) h_step_hyp_14068 hB hC
    nlinarith [mul_le_mul_of_nonneg_left h_abs_hyp_162 h_eq_hyp_7056, mul_le_mul_of_nonneg_left norm_le_lem_26 hε.le]

theorem abelian_heights_eq_lem_348 : IsPrimeSpectrumDisjointExistsPred := by
  intro hE ε κ R₀ K _ _ P A B C σ₀ hε hκ _ hB hC _ core_arithmetic_eq_lem_15176
  obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := log_exists_of_prime_spectrum_lem hE ε κ R₀ P A B C hε hκ hB hC σ₀ core_arithmetic_eq_lem_15176
  exact ⟨L, h1, h2, h3, h4⟩

end Corollaries.SumProduct
