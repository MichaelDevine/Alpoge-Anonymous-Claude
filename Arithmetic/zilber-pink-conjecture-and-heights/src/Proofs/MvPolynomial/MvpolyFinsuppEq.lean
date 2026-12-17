import Proofs.WittVector.WittMvpolySubmodule29

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private lemma aux_eq_lem_12973 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : aux_sym_384 (fun _ : ι => n) → aux_sym_384 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p ω' (a.mapDomain e) = c * aux_sym_377 p ω a := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [aux_sym_3308, he, hω, nsmul_eq_mul]
  ring

private lemma aux_eq_lem_3679 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem aux_lem_9055 : primeDef_31 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 _ G hd
    have h : aux_sym_377 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (aux_eq_lem_12973 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 _ G hd
    have h : γ ≤ aux_sym_377 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (aux_eq_lem_12973 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
