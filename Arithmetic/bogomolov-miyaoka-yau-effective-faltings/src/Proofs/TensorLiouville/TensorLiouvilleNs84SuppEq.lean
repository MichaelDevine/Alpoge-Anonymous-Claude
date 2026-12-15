import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

namespace Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleNs84

open Arithmetic2.CoreArithmeticNs3662
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem supp_eq_lem (L : LinearRecurrenceNs64) {a : F} (ha : a ≠ 0) (R : Place k F) : core_arithmetic_eq_lem_300 k a R = R.nat_deg_exists_lem a := by
  unfold core_arithmetic_eq_lem_300 SchemesCurvesNs8.wittCoeffWittDef
  split_ifs with h
  · rfl
  · exact absurd (L.val_fld_6160 k F a ha) h

theorem tensor_liouville_iff_lem_18 (L : LinearRecurrenceNs64) (R : Place k F) {a : F} (ha : a ≠ 0) :
    R.nat_deg_exists_lem a < 0 ↔ a ∉ R.R := by
  rw [L.val_fld_892 k F R a, Place.suppSumProdDef]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [MatrixLinearNs232 k F] in
theorem tensor_liouville_le_lem_136 (D : SchemesCurvesNs8 k F) {R R' : Place k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.artinGaloisDef_748 := by
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [MatrixLinearNs232 k F] in
theorem supp_le_lem (D : SchemesCurvesNs8 k F) (R : Place k F) : max 0 (-D R) ≤ D.artinGaloisDef_748 := by
  unfold SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem tensor_liouville_lt_lem_18 (L : LinearRecurrenceNs64) {a : F} (ha : a ≠ 0) (h : 0 < (core_arithmetic_eq_lem_300 k a).artinGaloisDef_748) :
    ∃ R : Place k F, R.nat_deg_exists_lem a < 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  apply h.ne'
  unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [supp_eq_lem L ha]
  have := coeff_ne_zero_of_val_lem R
  omega

theorem schemes_curves_exists_lem_156 (L : LinearRecurrenceNs64) (P : Place k F) (N : ℕ) (hN : 2 * (genus k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.nat_deg_exists_lem f = -N ∧ ∀ R, R ≠ P → R.suppSumProdDef 0 f := by
  have IsPolyCoeffNatDegLePred6 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single P (N : ℤ)) = N := by simp [SchemesCurvesNs8.deg_ne_lem]
  have h1 := L.val_fld_6142 k F (Finsupp.single P (N : ℤ)) P (by rw [IsPolyCoeffNatDegLePred6]; exact hN)
  have hnle : ¬ matrixDef_200 k (Finsupp.single P (N : ℤ)) ≤
      matrixDef_200 k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.val_fld_3990 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, h_finrank_hyp_58⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.val_fld_2362] at hfE h_finrank_hyp_58
  push Not at h_finrank_hyp_58
  obtain ⟨R, hR⟩ := h_finrank_hyp_58
  by_cases h_step_hyp_37434 : R = P
  · subst h_step_hyp_37434
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [Place.suppSumProdDef, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm h_step_hyp_37434] using h3

theorem tensor_liouville_eq_lem_956 (L : LinearRecurrenceNs64) {f : F} (hf : f ≠ 0) (P : Place k F) (N : ℕ)
    (hP : P.nat_deg_exists_lem f = -N) (hR : ∀ R, R ≠ P → R.suppSumProdDef 0 f) : (core_arithmetic_eq_lem_300 k f).artinGaloisDef_748 = N := by
  unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [supp_eq_lem L hf, hP]
    omega
  · intro R _ h_step_hyp_37434
    dsimp only
    rw [supp_eq_lem L hf]
    rcases hR R h_step_hyp_37434 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleNs84

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open Arithmetic2.CoreArithmeticNs3662 Arithmetic2.Parshin Filter TensorLiouvilleNs84

theorem tensor_liouville_eq_lem_534 : IsMatrixLinearEqPred20 := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (Place k (F i)) := fun i => by
    have := L.val_fld_5518 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * genus k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * genus k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hfP, hfR⟩ := schemes_curves_exists_lem_156 L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact core_arithmetic_eq_zero_lem_46 (by rw [hc, h0, map_zero])
    · have := L.val_fld_270 k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have h_eq_hyp_9836 := (L.artinGaloisDef_748 k₀ F₀ f hnc).2
  rw [tensor_liouville_eq_lem_956 L core_arithmetic_eq_zero_lem_46 P N hfP hfR] at h_eq_hyp_9836
  have h_step_hyp_40556 : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (core_arithmetic_eq_lem_300 k (Φ i f)).artinGaloisDef_748 = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.artinGaloisDef_748 k (F i) (Φ i f) hi.1).2, hi.2, h_eq_hyp_9836]
  have h_step_hyp_41154 : f ∉ P.R := (tensor_liouville_iff_lem_18 L P core_arithmetic_eq_zero_lem_46).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, Place k (F i), (∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i f) < 0) →
      IsTendstoCoeffEventuallyPred U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) ∧
        (Q i).nat_deg_exists_lem (Φ i f) = -(N : ℤ) * (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, h_step_hyp_40556] with i h1 h2
      exact (tensor_liouville_iff_lem_18 L (Q i) h2.1).mp h1
    have hT : IsTendstoCoeffEventuallyPred U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with h_supp_mem_hyp_54 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((h_supp_mem_hyp_54 f).and hnot).exists
        exact absurd h1 h2
      · have h_eq_hyp_7050 : P' = P := by
          by_contra coeff_ne_zero_of_val_lem
          have hm : f ∈ P'.R := (L.val_fld_892 k₀ F₀ P' f).mpr (hfR P' coeff_ne_zero_of_val_lem)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact h_eq_hyp_7050 ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have core_arithmetic_eq_lem_7230 : ∀ᶠ i in U, ∀ R : Place k (F i), R.nat_deg_exists_lem (Φ i f) < 0 →
      0 < R.nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) ∧ R.nat_deg_exists_lem (Φ i f) = -(N : ℤ) * R.nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) := by
    refine tensor_liouville_eventually_lem_4 U (fun i (R : Place k (F i)) => R.nat_deg_exists_lem (Φ i f) < 0 →
      0 < R.nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) ∧ R.nat_deg_exists_lem (Φ i f) = -(N : ℤ) * R.nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).nat_deg_exists_lem (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, Place k (F i) := fun i => Classical.epsilon fun R : Place k (F i) => R.nat_deg_exists_lem (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i f) < 0 := by
    filter_upwards [h_step_hyp_40556] with i hi
    exact Classical.epsilon_spec (tensor_liouville_lt_lem_18 L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).nat_deg_exists_lem (Φ i P.polynomial_rings_exists_lem_18) = 1 ∧
      ∀ R : Place k (F i), R.nat_deg_exists_lem (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, core_arithmetic_eq_lem_7230, h_step_hyp_40556] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := supp_le_lem (core_arithmetic_eq_lem_300 k (Φ i f)) (Q i)
    rw [supp_eq_lem L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨e2, matrix_linear_eq_lem_6442⟩ := ha R hR
    have h2 := tensor_liouville_le_lem_136 (core_arithmetic_eq_lem_300 k (Φ i f)) coeff_ne_zero_of_val_lem
    rw [supp_eq_lem L hp.1, supp_eq_lem L hp.1, hp.2, he1, matrix_linear_eq_lem_6442] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => h_step_hyp_41154 ((hT' f).mpr h)
  filter_upwards [hnot, hfin, h_step_hyp_40556] with i h1 h2 h3
  exact h2.2 _ ((tensor_liouville_iff_lem_18 L (Q' i) h3.1).mpr h1)

end Arithmetic2.Parshin.CoreArithmeticNs48
