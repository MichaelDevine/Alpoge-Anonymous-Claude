import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

open Filter Topology

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

variable {d : ℕ}

private noncomputable def IsAbsLtPred6 (R : ArtinGaloisNs14 d) (a : ℝ) (b : ConvexMeasureNs18 d) : Finset (Fin d) :=
  {i | (R.y b i).re < a}

private lemma combinatorics_graph_mem_lem_126 (R : ArtinGaloisNs14 d) (a : ℝ) (b : ConvexMeasureNs18 d) {p q : Fin d}
    (hp : p ∈ IsAbsLtPred6 R a b) (hqp : q < p) : q ∈ IsAbsLtPred6 R a b := by
  simp only [IsAbsLtPred6, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h := (Prod.Lex.lt_iff' (α := ℝ) (β := ℝ)).1 (R.sorted b hqp)
  exact lt_of_le_of_lt h.1 hp

private lemma combinatorics_graph_eq_of_card_lem_14 {S T : Finset (Fin d)}
    (hS : ∀ p ∈ S, ∀ q, q < p → q ∈ S) (hT : ∀ p ∈ T, ∀ q, q < p → q ∈ T)
    (hc : S.card = T.card) : S = T := by
  have h_le_hyp_7034 : S ⊆ T ∨ T ⊆ S := by
    by_contra h
    simp only [not_or, Finset.not_subset] at h
    obtain ⟨⟨s, hsS, h_sum_hyp_338⟩, ⟨t, htT, htS⟩⟩ := h
    rcases lt_trichotomy s t with hst | rfl | primeSpectrumIdealPrimeDef
    · exact h_sum_hyp_338 (hT t htT s hst)
    · exact h_sum_hyp_338 htT
    · exact htS (hS s hsS t primeSpectrumIdealPrimeDef)
  rcases h_le_hyp_7034 with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma combinatorics_graph_eventually_of_cont_lem_2 (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (IsAbsLtPred6 R a (x θ)).map (R.π (x θ) (x θ')).toEmbedding =
      IsAbsLtPred6 R a (x θ') := by
  have hi : ∀ i, ∀ᶠ θ' in 𝓝 θ,
      ((R.y (x θ) i).re < a ↔ (R.y (x θ') (R.π (x θ) (x θ') i)).re < a) := by
    intro i
    have ht : Tendsto (fun θ' => (R.y (x θ') (R.π (x θ) (x θ') i)).re) (𝓝 θ)
        (𝓝 (R.y (x θ) i).re) :=
      (Complex.continuous_re.tendsto _).comp ((R.sum_ne_zero_of_abs_lem (x θ) i).comp (hx.tendsto θ))
    rcases (ha θ i).lt_or_gt with h | h
    · filter_upwards [ht.eventually_lt_const h] with θ' h'
      exact iff_of_true h h'
    · filter_upwards [ht.eventually_const_lt h] with θ' h'
      exact iff_of_false (not_lt.2 h.le) (not_lt.2 h'.le)
  filter_upwards [Filter.eventually_all.2 hi] with θ' h
  ext j
  rw [Finset.mem_map_equiv]
  simp only [IsAbsLtPred6, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Equiv.apply_symm_apply]

private lemma combinatorics_graph_eq_of_cont_lem_6 (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    IsAbsLtPred6 R a (x θ) = IsAbsLtPred6 R a (x 0) := by
  have hlc : IsLocallyConstant fun θ => IsAbsLtPred6 R a (x θ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [combinatorics_graph_eventually_of_cont_lem_2 R x a hx ha θ] with θ' h
    refine combinatorics_graph_eq_of_card_lem_14 (fun p hp q hq => combinatorics_graph_mem_lem_126 R a _ hp hq)
      (fun p hp q hq => combinatorics_graph_mem_lem_126 R a _ hp hq) ?_
    rw [← h, Finset.card_map]
  exact hlc.apply_eq_of_preconnectedSpace θ 0

private lemma combinatorics_graph_eq_lem_2514 (R : ArtinGaloisNs14 d) (x : ℝ → ConvexMeasureNs18 d) (f : ℝ → MulAut (Order.CoreArithmeticNs212 d))
    (c : Order.CoreArithmeticNs212 d) (hf : CoreArithmeticNs72 R.K x f) (h0 : f 0 = 1)
    (hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') c = c) (θ : ℝ) : f θ c = c := by
  have hlc : IsLocallyConstant fun θ => (f θ c = c) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [hf θ, hK θ] with θ' h1 h2
    rw [h1, MulAut.mul_apply]
    exact propext ⟨fun h => (R.K _ _).injective (h.trans h2.symm), fun h => by rw [h, h2]⟩
  have := hlc.apply_eq_of_preconnectedSpace θ 0
  rw [this, h0]
  rfl

theorem combinatorics_graph_eq_lem_4008 : WittSubspaceNs788 := by
  intro d R x a g hx ha hg
  obtain ⟨f, hf, h0, h2π⟩ := hg
  subst h2π
  refine ⟨combinatorics_graph_eq_lem_2514 R x f _ hf h0 (fun θ => Filter.Eventually.of_forall fun θ' => ?_) _,
    combinatorics_graph_eq_lem_2514 R x f _ hf h0 (fun θ => ?_) _⟩
  · rw [R.low _ _ Finset.univ (fun p _ q hq => absurd (Finset.mem_univ q) hq),
      Finset.map_univ_equiv]
  · filter_upwards [combinatorics_graph_eventually_of_cont_lem_2 R x a hx ha θ] with θ' h
    have hθ := combinatorics_graph_eq_of_cont_lem_6 R x a hx ha θ
    have h_step_hyp_27092 := combinatorics_graph_eq_of_cont_lem_6 R x a hx ha θ'
    have e : ({i | (R.y (x 0) i).re < a} : Finset (Fin d)) = IsAbsLtPred6 R a (x θ) := hθ.symm
    rw [e, R.low _ _ _ (fun p hp q hq hqp => absurd (combinatorics_graph_mem_lem_126 R a _ hp hqp) hq), h,
      h_step_hyp_27092, hθ]

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
