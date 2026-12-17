import Proofs.General.AuxLemmas957

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

variable {d : ℕ}

private noncomputable def finsetDef_28 (R : AuxNs141 d) (a : ℝ) (b : AuxNs46 d) : Finset (Fin d) :=
  {i | (R.y b i).re < a}

private lemma aux_mem_lem_837 (R : AuxNs141 d) (a : ℝ) (b : AuxNs46 d) {p q : Fin d}
    (hp : p ∈ finsetDef_28 R a b) (hqp : q < p) : q ∈ finsetDef_28 R a b := by
  simp only [finsetDef_28, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h := (Prod.Lex.lt_iff' (α := ℝ) (β := ℝ)).1 (R.sorted b hqp)
  exact lt_of_le_of_lt h.1 hp

private lemma eq_of_finset_card_lem_8 {S T : Finset (Fin d)}
    (hS : ∀ p ∈ S, ∀ q, q < p → q ∈ S) (hT : ∀ p ∈ T, ∀ q, q < p → q ∈ T)
    (hc : S.card = T.card) : S = T := by
  have h_step_25190 : S ⊆ T ∨ T ⊆ S := by
    by_contra h
    simp only [not_or, Finset.not_subset] at h
    obtain ⟨⟨s, hsS, h_step_53037⟩, ⟨t, htT, htS⟩⟩ := h
    rcases lt_trichotomy s t with hst | rfl | aux_sym_1270
    · exact h_step_53037 (hT t htT s hst)
    · exact h_step_53037 htT
    · exact htS (hS s hsS t aux_sym_1270)
  rcases h_step_25190 with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma eventually_nhds_of_continuous_lem_2 (R : AuxNs141 d) (x : ℝ → AuxNs46 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (finsetDef_28 R a (x θ)).map (R.π (x θ) (x θ')).toEmbedding =
      finsetDef_28 R a (x θ') := by
  have hi : ∀ i, ∀ᶠ θ' in 𝓝 θ,
      ((R.y (x θ) i).re < a ↔ (R.y (x θ') (R.π (x θ) (x θ') i)).re < a) := by
    intro i
    have ht : Tendsto (fun θ' => (R.y (x θ') (R.π (x θ) (x θ') i)).re) (𝓝 θ)
        (𝓝 (R.y (x θ) i).re) :=
      (Complex.continuous_re.tendsto _).comp ((R.aux_sym_3679 (x θ) i).comp (hx.tendsto θ))
    rcases (ha θ i).lt_or_gt with h | h
    · filter_upwards [ht.eventually_lt_const h] with θ' h'
      exact iff_of_true h h'
    · filter_upwards [ht.eventually_const_lt h] with θ' h'
      exact iff_of_false (not_lt.2 h.le) (not_lt.2 h'.le)
  filter_upwards [Filter.eventually_all.2 hi] with θ' h
  ext j
  rw [Finset.mem_map_equiv]
  simp only [finsetDef_28, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Equiv.apply_symm_apply]

private lemma eq_of_continuous_lem_9 (R : AuxNs141 d) (x : ℝ → AuxNs46 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    finsetDef_28 R a (x θ) = finsetDef_28 R a (x 0) := by
  have hlc : IsLocallyConstant fun θ => finsetDef_28 R a (x θ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [eventually_nhds_of_continuous_lem_2 R x a hx ha θ] with θ' h
    refine eq_of_finset_card_lem_8 (fun p hp q hq => aux_mem_lem_837 R a _ hp hq)
      (fun p hp q hq => aux_mem_lem_837 R a _ hp hq) ?_
    rw [← h, Finset.card_map]
  exact hlc.apply_eq_of_preconnectedSpace θ 0

private lemma eq_of_eventually_nhds_lem (R : AuxNs141 d) (x : ℝ → AuxNs46 d) (f : ℝ → MulAut (Order.aux_sym_348 d))
    (c : Order.aux_sym_348 d) (hf : AuxNs136 R.K x f) (h0 : f 0 = 1)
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

theorem aux_lem_21425 : AuxNs4590 := by
  intro d R x a g hx ha hg
  obtain ⟨f, hf, h0, h2π⟩ := hg
  subst h2π
  refine ⟨eq_of_eventually_nhds_lem R x f _ hf h0 (fun θ => Filter.Eventually.of_forall fun θ' => ?_) _,
    eq_of_eventually_nhds_lem R x f _ hf h0 (fun θ => ?_) _⟩
  · rw [R.low _ _ Finset.univ (fun p _ q hq => absurd (Finset.mem_univ q) hq),
      Finset.map_univ_equiv]
  · filter_upwards [eventually_nhds_of_continuous_lem_2 R x a hx ha θ] with θ' h
    have hθ := eq_of_continuous_lem_9 R x a hx ha θ
    have h_step_23956 := eq_of_continuous_lem_9 R x a hx ha θ'
    have e : ({i | (R.y (x 0) i).re < a} : Finset (Fin d)) = finsetDef_28 R a (x θ) := hθ.symm
    rw [e, R.low _ _ _ (fun p hp q hq hqp => absurd (aux_mem_lem_837 R a _ hp hqp) hq), h,
      h_step_23956, hθ]

end aux_sym_5167.aux_sym_7962.AuxNs5779
