module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

variable {K : Type} [Field K] {r k : ℕ}

private def finsetDef_176 (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def finsetDef_279 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, finsetCardSumDef_4 (fun j => a j * (auxDef_10911 (β j) n : K)) I ∧
    ρ = finsetDef_98 β I (j₀ I) n}

private theorem prod_eq_lem_87 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    auxDef_10911 γ n / auxDef_10911 δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [auxDef_10911, div_zpow, Finset.prod_div_distrib]

private theorem iff_of_finset_lem_45 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    finsetDef_98 β I j₀ n = finsetDef_98 β I j₀ n' ↔ ∀ j ∈ I,
      auxDef_10911 (β j) n / auxDef_10911 (β j₀) n =
        auxDef_10911 (β j) n' / auxDef_10911 (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [finsetDef_98, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [finsetDef_98, hj, h j hj, ↓reduceIte]
    · simp only [finsetDef_98, hj, ↓reduceIte]

private theorem sum_eq_zero_of_finset_lem (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : finsetDef_98 β I j₀ n = finsetDef_98 β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (auxDef_10911 (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (auxDef_10911 (β j) n : K) = 0 := by
  rw [iff_of_finset_lem_45] at h
  have key : ∀ j ∈ I, auxDef_10911 (β j) n =
      auxDef_10911 (β j₀) n / auxDef_10911 (β j₀) n' * auxDef_10911 (β j) n' := by
    intro j hj
    have hq := h j hj
    calc auxDef_10911 (β j) n
        = auxDef_10911 (β j) n / auxDef_10911 (β j₀) n * auxDef_10911 (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = auxDef_10911 (β j) n' / auxDef_10911 (β j₀) n' * auxDef_10911 (β j₀) n := by rw [hq]
      _ = auxDef_10911 (β j₀) n / auxDef_10911 (β j₀) n' * auxDef_10911 (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (auxDef_10911 (β j) n : K)
      = ∑ j ∈ I, ((auxDef_10911 (β j₀) n / auxDef_10911 (β j₀) n' : Kˣ) : K) *
          (a j * (auxDef_10911 (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem eq_zero_of_finset_sum_lem (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : finsetDef_176 a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (auxDef_10911 (β j) n : K) = 0) : sumDef_82 a β n = 0 := by
  unfold sumDef_82
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J aux_sym_5952 aux_sym_8036 => hP.1 I hI J aux_sym_5952 aux_sym_8036]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra aux_sym_8036
    have ha : a j ≠ 0 := fun h => aux_sym_8036 (by simp [h])
    obtain ⟨I, hIP, h_step_10507⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, h_step_10507⟩)

private theorem of_number_field_finset_lem_5 [NumberField K] (h_step_49886 : numberFieldFinsetDef_8)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (aux_sym_1391 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (finsetDef_279 a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact h_step_49886 K r k a β I (j₀ I) (aux_sym_1391 I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, h_step_27897, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := h_step_27897.1
    simp [hI] at hcard

private theorem aux_lem_29323 : auxDef_8822 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem eq_of_finset_lem_352 (h_step_43362 : iUnionIInterProdDef) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, finsetDef_279 a β j₀ I) :
    auxDef_8822 {n | finsetDef_176 a P ∧
      ∀ I : P, finsetDef_98 β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : finsetDef_176 a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        finsetCardSumDef_4 (fun j => a j * (auxDef_10911 (β j) n : K)) I ∧
          (ρ I : Fin r → K) = finsetDef_98 β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have h_step_10179 : {n | finsetDef_176 a P ∧
        ∀ I : P, finsetDef_98 β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            auxDef_10911 (β j) (n' I) / auxDef_10911 (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, iff_of_finset_lem_45]
      constructor
      · intro h j _
        rw [← prod_eq_lem_87]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← prod_eq_lem_87] at hj'
    rw [h_step_10179]
    exact h_step_43362.2.2 k _ _ fun I => h_step_43362.2.2 k _ _ fun j =>
      h_step_43362.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => auxDef_10911 (β j) (n' I) / auxDef_10911 (β (j₀ I)) (n' I))
  · convert (aux_lem_29323 : auxDef_8822 (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem eq_zero_of_number_field_finset_lem [NumberField K] (h_step_38647 : finsetSumDef_83)
    (h_step_49886 : numberFieldFinsetDef_8) (h_step_43362 : iUnionIInterProdDef) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (aux_sym_1391 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    auxDef_8822 {n | sumDef_82 a β n = 0} := by
  have : ∀ I, Finite (finsetDef_279 a β j₀ I) := fun I =>
    (of_number_field_finset_lem_5 h_step_49886 a β j₀ aux_sym_1391 I).to_subtype
  have h_step_10179 : {n | sumDef_82 a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, finsetDef_279 a β j₀ I,
        {n | finsetDef_176 a x.1 ∧ ∀ I : x.1, finsetDef_98 β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, aux_sym_2099, hdisj, hcov⟩ :=
        h_step_38647 K (Fin r) (fun j => a j * (auxDef_10911 (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨finsetDef_98 β I (j₀ I) n, n, aux_sym_2099 I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine eq_zero_of_finset_sum_lem a β P n hP fun I hI => ?_
      obtain ⟨n', h_step_27897, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact sum_eq_zero_of_finset_lem a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') h_step_27897.2.2.1
  rw [h_step_10179]
  exact h_step_43362.2.1 k _ _ fun x => eq_of_finset_lem_352 h_step_43362 a β j₀ x.1 x.2

theorem aux_lem_31243 : auxDef_11471 := by
  intro h_step_38647 h_step_49886 h_step_43362 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have h_step_10179 : {n : Fin k → ℤ | sumDef_82 a β n = 0} = Set.univ := by
      ext n
      simp [sumDef_82]
    rw [h_step_10179]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact eq_zero_of_number_field_finset_lem h_step_38647 h_step_49886 h_step_43362 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end aux_sym_5167.AuxNs191.AuxNs380
