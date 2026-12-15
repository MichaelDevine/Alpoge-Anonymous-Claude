import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private lemma matrix_linear_eq_lem_11036 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : ConvexMeasureNs106 (fun _ : ι => n) → ConvexMeasureNs106 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p ω' (a.mapDomain e) = c * deg_ne_lem p ω a := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [val_iff_lem_160, he, hω, nsmul_eq_mul]
  ring

private lemma supp_exists_lem_10 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem polynomial_rings_eq_lem_1960 : IsPrimeLePred28 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 _ G hd
    have h : deg_ne_lem p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (matrix_linear_eq_lem_11036 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := supp_exists_lem_10 _ G hd
    have h : γ ≤ deg_ne_lem p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (matrix_linear_eq_lem_11036 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
