module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

variable {K : Type} [Field K] {r k : ℕ}

private def IsDisjointExistsPred6 (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def coreArithmeticDef_1814 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, IsCardSumNeZeroPred (fun j => a j * (sumDef_510 (β j) n : K)) I ∧
    ρ = coreArithmeticDef_628 β I (j₀ I) n}

private theorem prod_eq_lem_294 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    sumDef_510 γ n / sumDef_510 δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [sumDef_510, div_zpow, Finset.prod_div_distrib]

private theorem core_arithmetic_iff_lem_684 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    coreArithmeticDef_628 β I j₀ n = coreArithmeticDef_628 β I j₀ n' ↔ ∀ j ∈ I,
      sumDef_510 (β j) n / sumDef_510 (β j₀) n =
        sumDef_510 (β j) n' / sumDef_510 (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [coreArithmeticDef_628, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [coreArithmeticDef_628, hj, h j hj, ↓reduceIte]
    · simp only [coreArithmeticDef_628, hj, ↓reduceIte]

private theorem sum_eq_zero_lem_14 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : coreArithmeticDef_628 β I j₀ n = coreArithmeticDef_628 β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (sumDef_510 (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (sumDef_510 (β j) n : K) = 0 := by
  rw [core_arithmetic_iff_lem_684] at h
  have key : ∀ j ∈ I, sumDef_510 (β j) n =
      sumDef_510 (β j₀) n / sumDef_510 (β j₀) n' * sumDef_510 (β j) n' := by
    intro j hj
    have hq := h j hj
    calc sumDef_510 (β j) n
        = sumDef_510 (β j) n / sumDef_510 (β j₀) n * sumDef_510 (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = sumDef_510 (β j) n' / sumDef_510 (β j₀) n' * sumDef_510 (β j₀) n := by rw [hq]
      _ = sumDef_510 (β j₀) n / sumDef_510 (β j₀) n' * sumDef_510 (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (sumDef_510 (β j) n : K)
      = ∑ j ∈ I, ((sumDef_510 (β j₀) n / sumDef_510 (β j₀) n' : Kˣ) : K) *
          (a j * (sumDef_510 (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem core_arithmetic_eq_zero_of_sum_lem_2 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : IsDisjointExistsPred6 a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (sumDef_510 (β j) n : K) = 0) : multiTorusFourierSum a β n = 0 := by
  unfold multiTorusFourierSum
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J matrix_eq_zero_lem_168 coeff_ne_zero_of_val_lem => hP.1 I hI J matrix_eq_zero_lem_168 coeff_ne_zero_of_val_lem]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra coeff_ne_zero_of_val_lem
    have ha : a j ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by simp [h])
    obtain ⟨I, hIP, h_le_hyp_2860⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, h_le_hyp_2860⟩)

private theorem core_arithmetic_finite_lem_8 [NumberField K] (h_discr_finrank_eq_hyp_2 : AbsStruct52)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (prop_fld_236 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (coreArithmeticDef_1814 a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact h_discr_finrank_eq_hyp_2 K r k a β I (j₀ I) (prop_fld_236 I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, h_cont_hyp_126, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := h_cont_hyp_126.1
    simp [hI] at hcard

private theorem abs_mem_lem_382 : IsAbsExistsPred230 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem abs_eq_lem_1226 (h_step_hyp_49010 : AbsProdStruct) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, coreArithmeticDef_1814 a β j₀ I) :
    IsAbsExistsPred230 {n | IsDisjointExistsPred6 a P ∧
      ∀ I : P, coreArithmeticDef_628 β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : IsDisjointExistsPred6 a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        IsCardSumNeZeroPred (fun j => a j * (sumDef_510 (β j) n : K)) I ∧
          (ρ I : Fin r → K) = coreArithmeticDef_628 β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have h_closed_hyp_32 : {n | IsDisjointExistsPred6 a P ∧
        ∀ I : P, coreArithmeticDef_628 β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            sumDef_510 (β j) (n' I) / sumDef_510 (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, core_arithmetic_iff_lem_684]
      constructor
      · intro h j _
        rw [← prod_eq_lem_294]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← prod_eq_lem_294] at hj'
    rw [h_closed_hyp_32]
    exact h_step_hyp_49010.2.2 k _ _ fun I => h_step_hyp_49010.2.2 k _ _ fun j =>
      h_step_hyp_49010.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => sumDef_510 (β j) (n' I) / sumDef_510 (β (j₀ I)) (n' I))
  · convert (abs_mem_lem_382 : IsAbsExistsPred230 (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem abs_eq_zero_lem_26 [NumberField K] (h_dvd_hyp_170 : DisjointSumStruct)
    (h_discr_finrank_eq_hyp_2 : AbsStruct52) (h_step_hyp_49010 : AbsProdStruct) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (prop_fld_236 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    IsAbsExistsPred230 {n | multiTorusFourierSum a β n = 0} := by
  have : ∀ I, Finite (coreArithmeticDef_1814 a β j₀ I) := fun I =>
    (core_arithmetic_finite_lem_8 h_discr_finrank_eq_hyp_2 a β j₀ prop_fld_236 I).to_subtype
  have h_closed_hyp_32 : {n | multiTorusFourierSum a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, coreArithmeticDef_1814 a β j₀ I,
        {n | IsDisjointExistsPred6 a x.1 ∧ ∀ I : x.1, coreArithmeticDef_628 β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, artin_galois_exists_of_submodule_matrix_lem, hdisj, hcov⟩ :=
        h_dvd_hyp_170 K (Fin r) (fun j => a j * (sumDef_510 (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨coreArithmeticDef_628 β I (j₀ I) n, n, artin_galois_exists_of_submodule_matrix_lem I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine core_arithmetic_eq_zero_of_sum_lem_2 a β P n hP fun I hI => ?_
      obtain ⟨n', h_cont_hyp_126, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact sum_eq_zero_lem_14 a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') h_cont_hyp_126.2.2.1
  rw [h_closed_hyp_32]
  exact h_step_hyp_49010.2.1 k _ _ fun x => abs_eq_lem_1226 h_step_hyp_49010 a β j₀ x.1 x.2

theorem abs_eq_zero_lem_446 : IsWittSubspaceEqPred1286 := by
  intro h_dvd_hyp_170 h_discr_finrank_eq_hyp_2 h_step_hyp_49010 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have h_closed_hyp_32 : {n : Fin k → ℤ | multiTorusFourierSum a β n = 0} = Set.univ := by
      ext n
      simp [multiTorusFourierSum]
    rw [h_closed_hyp_32]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact abs_eq_zero_lem_26 h_dvd_hyp_170 h_discr_finrank_eq_hyp_2 h_step_hyp_49010 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end Arithmetic2.Roth.Subspace2
