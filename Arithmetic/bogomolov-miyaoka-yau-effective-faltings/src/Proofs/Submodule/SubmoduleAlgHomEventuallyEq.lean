import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102

namespace aux_sym_5167.AuxNs6225.AuxNs96.SubmoduleAlgHomNs

open aux_sym_5167.AuxNs6291
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_171 (L : AuxNs2638) {a : F} (ha : a ≠ 0) (R : aux_sym_9762 k F) : aux_decl_448 k a R = R.aux_sym_61 a := by
  unfold aux_decl_448 AuxNs84.auxDef_165
  split_ifs with h
  · rfl
  · exact absurd (L.fld_2726 k F a ha) h

theorem aux_iff_lem_371 (L : AuxNs2638) (R : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) :
    R.aux_sym_61 a < 0 ↔ a ∉ R.R := by
  rw [L.aux_sym_1768 k F R a, aux_sym_9762.aux_decl_218]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [AuxNs699 k F] in
theorem aux_le_lem_4748 (D : AuxNs84 k F) {R R' : aux_sym_9762 k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.aux_sym_5160 := by
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [AuxNs699 k F] in
theorem aux_le_lem_869 (D : AuxNs84 k F) (R : aux_sym_9762 k F) : max 0 (-D R) ≤ D.aux_sym_5160 := by
  unfold AuxNs84.aux_sym_5160
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem aux_lt_lem_550 (L : AuxNs2638) {a : F} (ha : a ≠ 0) (h : 0 < (aux_decl_448 k a).aux_sym_5160) :
    ∃ R : aux_sym_9762 k F, R.aux_sym_61 a < 0 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  apply h.ne'
  unfold AuxNs84.aux_sym_5160 Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [aux_sym_171 L ha]
  have := aux_sym_8036 R
  omega

theorem aux_lem_15996 (L : AuxNs2638) (P : aux_sym_9762 k F) (N : ℕ) (hN : 2 * (aux_sym_2928 k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.aux_sym_61 f = -N ∧ ∀ R, R ≠ P → R.aux_decl_218 0 f := by
  have aux_sym_8921 : AuxNs84.aux_sym_377 (Finsupp.single P (N : ℤ)) = N := by simp [AuxNs84.aux_sym_377]
  have h1 := L.fld_2718 k F (Finsupp.single P (N : ℤ)) P (by rw [aux_sym_8921]; exact hN)
  have hnle : ¬ aux_sym_2217 k (Finsupp.single P (N : ℤ)) ≤
      aux_sym_2217 k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.fld_1753 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, h_step_46521⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.aux_sym_3971] at hfE h_step_46521
  push Not at h_step_46521
  obtain ⟨R, hR⟩ := h_step_46521
  by_cases h_step_33053 : R = P
  · subst h_step_33053
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [aux_sym_9762.aux_decl_218, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm h_step_33053] using h3

theorem aux_eq_lem_16440 (L : AuxNs2638) {f : F} (hf : f ≠ 0) (P : aux_sym_9762 k F) (N : ℕ)
    (hP : P.aux_sym_61 f = -N) (hR : ∀ R, R ≠ P → R.aux_decl_218 0 f) : (aux_decl_448 k f).aux_sym_5160 = N := by
  unfold AuxNs84.aux_sym_5160 Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [aux_sym_171 L hf, hP]
    omega
  · intro R _ h_step_33053
    dsimp only
    rw [aux_sym_171 L hf]
    rcases hR R h_step_33053 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end aux_sym_5167.AuxNs6225.AuxNs96.SubmoduleAlgHomNs

namespace aux_sym_5167.AuxNs6225.AuxNs96

open aux_sym_5167.AuxNs6291 aux_sym_5167.AuxNs6225 Filter SubmoduleAlgHomNs

theorem aux_lem_18313 : auxDef_360 := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (aux_sym_9762 k (F i)) := fun i => by
    have := L.fld_2430 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * aux_sym_2928 k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * aux_sym_2928 k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, aux_sym_706, hfP, hfR⟩ := aux_lem_15996 L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact aux_sym_706 (by rw [hc, h0, map_zero])
    · have := L.fld_124 k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have h_step_56140 := (L.aux_sym_5160 k₀ F₀ f hnc).2
  rw [aux_eq_lem_16440 L aux_sym_706 P N hfP hfR] at h_step_56140
  have h_step_35823 : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (aux_decl_448 k (Φ i f)).aux_sym_5160 = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.aux_sym_5160 k (F i) (Φ i f) hi.1).2, hi.2, h_step_56140]
  have h_step_36328 : f ∉ P.R := (aux_iff_lem_371 L P aux_sym_706).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, aux_sym_9762 k (F i), (∀ᶠ i in U, (Q i).aux_sym_61 (Φ i f) < 0) →
      eventuallyDef_16 U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).aux_sym_61 (Φ i P.aux_sym_350) ∧
        (Q i).aux_sym_61 (Φ i f) = -(N : ℤ) * (Q i).aux_sym_61 (Φ i P.aux_sym_350) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, h_step_35823] with i h1 h2
      exact (aux_iff_lem_371 L (Q i) h2.1).mp h1
    have hT : eventuallyDef_16 U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with h_step_31574 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((h_step_31574 f).and hnot).exists
        exact absurd h1 h2
      · have h_step_40482 : P' = P := by
          by_contra aux_sym_8036
          have hm : f ∈ P'.R := (L.aux_sym_1768 k₀ F₀ P' f).mpr (hfR P' aux_sym_8036)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact h_step_40482 ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have aux_sym_3246 : ∀ᶠ i in U, ∀ R : aux_sym_9762 k (F i), R.aux_sym_61 (Φ i f) < 0 →
      0 < R.aux_sym_61 (Φ i P.aux_sym_350) ∧ R.aux_sym_61 (Φ i f) = -(N : ℤ) * R.aux_sym_61 (Φ i P.aux_sym_350) := by
    refine eventually_lem_2 U (fun i (R : aux_sym_9762 k (F i)) => R.aux_sym_61 (Φ i f) < 0 →
      0 < R.aux_sym_61 (Φ i P.aux_sym_350) ∧ R.aux_sym_61 (Φ i f) = -(N : ℤ) * R.aux_sym_61 (Φ i P.aux_sym_350)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).aux_sym_61 (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, aux_sym_9762 k (F i) := fun i => Classical.epsilon fun R : aux_sym_9762 k (F i) => R.aux_sym_61 (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).aux_sym_61 (Φ i f) < 0 := by
    filter_upwards [h_step_35823] with i hi
    exact Classical.epsilon_spec (aux_lt_lem_550 L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).aux_sym_61 (Φ i P.aux_sym_350) = 1 ∧
      ∀ R : aux_sym_9762 k (F i), R.aux_sym_61 (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, aux_sym_3246, h_step_35823] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := aux_le_lem_869 (aux_decl_448 k (Φ i f)) (Q i)
    rw [aux_sym_171 L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra aux_sym_8036
    obtain ⟨e2, aux_sym_5187⟩ := ha R hR
    have h2 := aux_le_lem_4748 (aux_decl_448 k (Φ i f)) aux_sym_8036
    rw [aux_sym_171 L hp.1, aux_sym_171 L hp.1, hp.2, he1, aux_sym_5187] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => h_step_36328 ((hT' f).mpr h)
  filter_upwards [hnot, hfin, h_step_35823] with i h1 h2 h3
  exact h2.2 _ ((aux_iff_lem_371 L (Q' i) h3.1).mpr h1)

end aux_sym_5167.AuxNs6225.AuxNs96
