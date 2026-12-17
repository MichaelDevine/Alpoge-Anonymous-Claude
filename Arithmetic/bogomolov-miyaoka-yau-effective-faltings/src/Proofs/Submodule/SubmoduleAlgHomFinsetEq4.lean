import Proofs.Valuation.ValuationRingHomAlgHomEq

namespace aux_sym_5167.AuxNs6291.Height.AuxNs5981

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (n : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single P n) = n := by
  simp [AuxNs84.aux_sym_377, Finsupp.sum_single_index]

theorem aux_lem_3547 (hC : AuxNs2638) {E : AuxNs84 k F} {f g : F} {P : aux_sym_9762 k F} (hf : f ∈ aux_sym_2217 k E)
    (hg : P.aux_sym_61 g = E P) : P.aux_decl_218 0 (f * g) := by
  have h1 := (hC.aux_sym_3971 k F E f).mp hf P
  have h2 : P.aux_decl_218 (E P) g := Or.inr hg.ge
  have := P.aux_sym_1014 hC.aux_sym_7194 h1 h2
  rwa [neg_add_cancel] at this

theorem aux_lem_7493 (hC : AuxNs2638) (E : AuxNs84 k F) (hg : aux_sym_2928 k F = 0) (hE : E.aux_sym_377 = 0) :
    ∃ s ∈ aux_sym_2217 k E, s ≠ 0 ∧ ∀ P : aux_sym_9762 k F, P.aux_sym_61 s = -E P := by
  have h1 := hC.fld_1690 k F E (by rw [hg, hE]; norm_num)
  rw [hg, hE] at h1
  have aux_sym_8036 : aux_sym_2217 k E ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    norm_num at h1
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  refine ⟨s, hs, hs0, fun P => ?_⟩
  have hP := hC.fld_544 k F (E - Finsupp.single P 1) (by rw [AuxNs84.aux_lem_22815, hE, finsupp_eq_lem_38]; norm_num)
  have hsP : s ∉ aux_sym_2217 k (E - Finsupp.single P 1) := by rw [hP]; simpa using hs0
  rw [hC.aux_sym_3971] at hs hsP
  push Not at hsP
  obtain ⟨Q, hQ⟩ := hsP
  by_cases hQP : Q = P
  · subst hQP
    have a := (Q.aux_iff_lem_967 hs0).mp (hs Q)
    have b : ¬ (-(E Q - 1) ≤ Q.aux_sym_61 s) := fun h => hQ ((Q.aux_iff_lem_967 hs0).mpr (by simpa using h))
    omega
  · exact absurd (by simpa [Finsupp.single_apply, Ne.symm hQP] using hs Q) hQ

theorem aux_ne_zero_lem_688 (hC : AuxNs2638) (E B : AuxNs84 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (aux_sym_8921 : 2 * (aux_sym_2928 k F : ℤ) ≤ (E - B).aux_sym_377 + 1) (P : aux_sym_9762 k F) (hP : P ∈ B.support) :
    ∃ f ∈ aux_sym_2217 k E, f ≠ 0 ∧ P.aux_sym_61 f = -E P ∧ ∀ Q ∈ B.support, Q ≠ P → Q.aux_decl_218 (-(E Q) + 1) f := by
  have hnb := hC.fld_2718 k F (E - B + Finsupp.single P 1) P (by rw [AuxNs84.aux_lem_25787, finsupp_eq_lem_38]; exact aux_sym_8921)
  rw [add_sub_cancel_right] at hnb
  have hle : aux_sym_2217 k (E - B) ≤ aux_sym_2217 k (E - B + Finsupp.single P 1) :=
    aux_le_lem_9854 hC.aux_sym_3971 (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one))
  have hlt : aux_sym_2217 k (E - B) < aux_sym_2217 k (E - B + Finsupp.single P 1) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hnb; omega
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  have aux_sym_706 : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
  have h_step_35973 := hB P hP
  have hB0 : ∀ Q, 0 ≤ B Q := fun Q => by
    by_cases hQ : Q ∈ B.support
    · rw [hB Q hQ]; norm_num
    · rw [Finsupp.notMem_support_iff.mp hQ]
  rw [hC.aux_sym_3971] at hf hf'
  push Not at hf'
  obtain ⟨aux_sym_9284, h_step_17208⟩ := hf'
  have h_step_2976 : aux_sym_9284 = P := by
    by_contra aux_sym_8036
    exact h_step_17208 (by simpa [Finsupp.single_apply, Ne.symm aux_sym_8036] using hf aux_sym_9284)
  subst h_step_2976
  have a := (aux_sym_9284.aux_iff_lem_967 aux_sym_706).mp (hf aux_sym_9284)
  have b : ¬ (-(E aux_sym_9284 - B aux_sym_9284) ≤ aux_sym_9284.aux_sym_61 f) := fun h => h_step_17208 ((aux_sym_9284.aux_iff_lem_967 aux_sym_706).mpr (by simpa using h))
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_eq_same, h_step_35973] at a b
  refine ⟨f, ?_, aux_sym_706, by omega, fun Q hQ hQP => ?_⟩
  · rw [hC.aux_sym_3971]
    intro Q
    refine Q.aux_lem_27824 ?_ (hf Q)
    by_cases hQP : Q = aux_sym_9284
    · subst hQP; simp [h_step_35973]
    · simp [Ne.symm hQP, hB0 Q]
  · have h := hf Q
    simp [Ne.symm hQP, hB Q hQ] at h
    exact Q.aux_lem_27824 (by omega) h

theorem aux_sym_290 (hC : AuxNs2638) (P : aux_sym_9762 k F) : P.val (0 : F) = 0 := by
  simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (0 : k)

theorem aux_eq_lem_14620 (hC : AuxNs2638) (E B : AuxNs84 k F) (hB : ∀ P ∈ B.support, B P = 1)
    (aux_sym_8921 : 2 * (aux_sym_2928 k F : ℤ) ≤ (E - B).aux_sym_377 + 1) (g : aux_sym_9762 k F → F)
    (hg : ∀ P ∈ B.support, g P ≠ 0 ∧ P.aux_sym_61 (g P) = E P) (c : aux_sym_9762 k F → k) :
    ∃ f ∈ aux_sym_2217 k E, ∀ P ∈ B.support, P.aux_decl_218 0 (f * g P) ∧ P.val (f * g P) = c P := by
  have hb : ∀ P ∈ B.support, ∃ f ∈ aux_sym_2217 k E, f ≠ 0 ∧ P.aux_sym_61 f = -E P ∧
      ∀ Q ∈ B.support, Q ≠ P → Q.aux_decl_218 (-(E Q) + 1) f := fun P hP => aux_ne_zero_lem_688 hC E B hB aux_sym_8921 P hP
  choose! e he using hb
  have hM := hC.aux_sym_7194
  have hA := hC.aux_sym_3120
  have hunit : ∀ P ∈ B.support, P.aux_sym_61 (e P * g P) = 0 := fun P hP => by
    rw [hM k F P _ _ (he P hP).2.1 (hg P hP).1, (he P hP).2.2.1, (hg P hP).2]; ring
  have aux_sym_6647 : ∀ P ∈ B.support, ∀ Q ∈ B.support, Q ≠ P → Q.aux_decl_218 1 (e P * g Q) := fun P hP Q hQ hQP => by
    have := Q.aux_sym_1014 hM ((he P hP).2.2.2 Q hQ hQP) (Or.inr (hg Q hQ).2.ge : Q.aux_decl_218 (E Q) (g Q))
    exact Q.aux_lem_27824 (by omega) this
  set a : aux_sym_9762 k F → k := fun P => P.val (e P * g P) with h_step_6211
  have ha : ∀ P ∈ B.support, a P ≠ 0 := fun P hP => by
    have h0 : e P * g P ≠ 0 := mul_ne_zero (he P hP).2.1 (hg P hP).1
    exact (P.aux_iff_lem_31 hC h0 (Or.inr (hunit P hP).ge)).mpr (hunit P hP)
  refine ⟨∑ P ∈ B.support, (c P * (a P)⁻¹) • e P,
    Submodule.sum_mem _ fun P hP => Submodule.smul_mem _ _ (he P hP).1, fun Q hQ => ?_⟩
  have key : Q.aux_decl_218 1 ((∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q)) := by
    have hsplit : (∑ P ∈ B.support, (c P * (a P)⁻¹) • e P) * g Q - algebraMap k F (c Q) =
        (∑ P ∈ B.support.erase Q, algebraMap k F (c P * (a P)⁻¹) * (e P * g Q)) +
          algebraMap k F (c Q * (a Q)⁻¹) * (e Q * g Q - algebraMap k F (a Q)) := by
      rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hQ]
      have hc : algebraMap k F (c Q) = algebraMap k F (c Q * (a Q)⁻¹) * algebraMap k F (a Q) := by
        rw [← map_mul, inv_mul_cancel_right₀ (ha Q hQ)]
      rw [hc]
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [hsplit]
    refine hA k F Q 1 _ _ (Q.sum_mem_of_finset_lem_38 hA _ 1 _ fun P hP => ?_) ?_
    · obtain ⟨hPQ, hP'⟩ := Finset.mem_erase.mp hP
      simpa using Q.aux_sym_1014 hM (Q.aux_sym_1816 hC.fld_124 (c P * (a P)⁻¹)) (aux_sym_6647 P hP' Q hQ (Ne.symm hPQ))
    · simpa using Q.aux_sym_1014 hM (Q.aux_sym_1816 hC.fld_124 (c Q * (a Q)⁻¹))
        (Q.alg_hom_lem_99 hC (Or.inr (hunit Q hQ).ge))
  refine ⟨?_, Q.aux_lem_611 hM hA hC.fld_124 hC.aux_sym_7926 key⟩
  have h2 := hA k F Q 0 _ _ (Q.aux_lem_27824 (by norm_num) key) (Q.aux_sym_1816 hC.fld_124 (c Q))
  rwa [sub_add_cancel] at h2

end aux_sym_5167.AuxNs6291.Height.AuxNs5981
