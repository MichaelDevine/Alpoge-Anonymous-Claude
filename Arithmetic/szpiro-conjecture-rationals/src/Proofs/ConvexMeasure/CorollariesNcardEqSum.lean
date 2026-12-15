module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem ncard_eq_of_sum_lem {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hP : IsAbelianHeightsMemPred4 (Gamma0 M) a c L) (hk : IsConvexMeasureExistsPred116 M a c L k w) :
    (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      (((((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
        (fun z : ℂ => (c : ℂ) * abelianHeightsDef_800 a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w + l}).encard : ℝ≥0∞) := by
  classical
  obtain ⟨τ, h_mem_hyp_3380, h_inj_hyp_208⟩ := hk
  choose γ hγ using fun i => ModularGroup.exists_smul_mem_fd (τ i)
  set σ : Fin k → SL(2, ℤ) ⧸ Gamma0 M := fun i => QuotientGroup.mk (γ i) with hσ
  set ρ : Fin k → ℍ := fun i => γ i • τ i with hρ
  have hout : ∀ i, ∃ g ∈ Gamma0 M, ((σ i).out)⁻¹ • ρ i = g • τ i := by
    intro i
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 M) (γ i)
    refine ⟨(g : SL(2, ℤ))⁻¹, (Gamma0 M).inv_mem g.2, ?_⟩
    rw [hσ, hρ]
    simp only
    rw [hg, ← mul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  choose g hgmem h_norm_hyp_92 using hout
  have h_step_hyp_7594 : ∀ i, (c : ℂ) * abelianHeightsDef_800 a (((σ i).out)⁻¹ • ρ i) - w ∈ L.lattice := by
    intro i
    rw [h_norm_hyp_92 i]
    have := L.lattice.add_mem (hP _ (hgmem i) (τ i)) (h_mem_hyp_3380 i)
    convert this using 1
    ring
  set S : L.lattice × (SL(2, ℤ) ⧸ Gamma0 M) → Set ℂ := fun q =>
    (((↑) : ℍ → ℂ) '' ModularGroup.fd) ∩
      (fun z : ℂ => (c : ℂ) * abelianHeightsDef_800 a ((q.2.out)⁻¹ • ofComplex z)) ⁻¹' {w + q.1} with hS
  set p : Fin k → L.lattice × (SL(2, ℤ) ⧸ Gamma0 M) := fun i => (⟨_, h_step_hyp_7594 i⟩, σ i) with hp
  have hmaps : ∀ i, ((ρ i : ℍ) : ℂ) ∈ S (p i) := by
    intro i
    refine ⟨⟨ρ i, hγ i, rfl⟩, ?_⟩
    simp only [hp, Set.mem_preimage, Set.mem_singleton_iff, ofComplex_apply]
    ring
  have hinj : ∀ i j, p i = p j → ((ρ i : ℍ) : ℂ) = ρ j → i = j := by
    intro i j h_step_hyp_54762 h_step_hyp_24196
    have hs : σ i = σ j := congrArg Prod.snd h_step_hyp_54762
    have h_le_hyp_10960 : ρ i = ρ j := UpperHalfPlane.ext h_step_hyp_24196
    have e : g i • τ i = g j • τ j := by rw [← h_norm_hyp_92, ← h_norm_hyp_92, hs, h_le_hyp_10960]
    refine h_inj_hyp_208 i j ((g j)⁻¹ * g i) (mul_mem (inv_mem (hgmem j)) (hgmem i)) ?_
    rw [mul_smul, e, ← mul_smul, inv_mul_cancel, one_smul]
  have h_step_hyp_26934 : ∀ q, ((Finset.univ.filter fun i => p i = q).card : ℕ∞) ≤ (S q).encard := by
    intro q
    set F := Finset.univ.filter fun i => p i = q with hF
    have h_step_hyp_49278 : Set.InjOn (fun i => ((ρ i : ℍ) : ℂ)) (F : Set (Fin k)) := by
      intro i hi j hj hij
      simp only [hF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      exact hinj i j (hi.trans hj.symm) hij
    rw [← Set.encard_coe_eq_coe_finsetCard, ← h_step_hyp_49278.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨i, hi, rfl⟩
    simp only [hF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    rw [← hi]
    exact hmaps i
  calc (k : ℝ≥0∞)
      = ∑ q ∈ Finset.univ.image p, (((Finset.univ.filter fun i => p i = q).card : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ q ∈ Finset.univ.image p, (((S q).encard : ℕ∞) : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
        exact h_step_hyp_26934 q
    _ ≤ ∑' q : L.lattice × (SL(2, ℤ) ⧸ Gamma0 M), (((S q).encard : ℕ∞) : ℝ≥0∞) :=
        ENNReal.sum_le_tsum _
    _ = _ := ENNReal.tsum_prod'

end Corollaries
