module
public import Proofs.Finset.FinsetCardCoeff

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs41

universe u

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma finset_eq_zero_lem (vertex : (ι → ℤ) → ι) :
    finsetCardCoeffDef vertex (0 : Finset ι → κ → auxDef_7772 ι B) = 0 := by
  funext K l
  ext a
  simp [finsetCardCoeffDef]

private lemma le_of_finset_card_lem_3 {n : ℕ} {μ : κ → ℤ}
    {c : Finset ι → κ → auxDef_7772 ι B} (hc : AuxNs3712 n c) (hμ : AuxNs4429 μ c)
    (htop : n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) (J : Finset ι) (l : κ)
    (a : ι → ℤ) (ha : a ∈ (c J l).coeff.support) : ∃ i, 0 ≤ a i := by
  by_cases aux_sym_5952 : ∃ i, i ∉ J
  · obtain ⟨i, hi⟩ := aux_sym_5952
    exact ⟨i, hc.aux_sym_7447 J l a ha i hi⟩
  push Not at aux_sym_5952
  have aux_sym_8036 : c J ≠ 0 := fun h => by simp [h] at ha
  have hn : n = Fintype.card ι := by
    rw [← hc.card_eq J aux_sym_8036, Finset.eq_univ_iff_forall.2 aux_sym_5952, Finset.card_univ]
  by_contra hneg
  push Not at hneg
  have hle : ∑ i, a i ≤ ∑ _i : ι, (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by linarith [hneg i]
  have := htop hn l
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hle
  linarith [hμ J l a ha]

theorem aux_lem_24033 : auxDef_12530.{u} := by
  intro hcone hcc ι B κ _ _ _ _ n μ c hc hμ hδ htop
  obtain ⟨hb, h_step_23268⟩ := hcc ι B κ (Classical.arbitrary ι) n μ c hc hμ
    (le_of_finset_card_lem_3 hc hμ htop)
  refine ⟨_, hb, h_step_23268, ?_⟩
  have h := hcone ι B κ (auxDef_11437 (Classical.arbitrary ι)) c
  rwa [hδ, finset_eq_zero_lem, add_zero] at h

end aux_sym_5167.aux_sym_6953.AuxNs41
