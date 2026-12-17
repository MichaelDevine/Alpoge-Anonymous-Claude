import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero
import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module AuxNs253
open scoped Classical NNReal

theorem SubmoduleNnrealNs2.aux_sym_105 {L : Type} [Field L] {S : AuxNs5357 L} (E : ∀ i, AuxNs84 L (S.K i)) (δ γ : S.aux_sym_10325) (h : γ.1 = δ.1)
    (aux_sym_8036 : γ ≠ δ) (h0 : (E δ.1).aux_sym_377 = 0) (hp : ∀ ε : S.aux_sym_10325, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, AuxNs84.aux_sym_377, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => aux_sym_8036 (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem aux_lem_11223 : auxDef_1850 := by
  intro AuxStruct114 K aux_sym_8744 cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := AuxStruct114.aux_sym_5632
  have hβ : β ∈ S.aux_decl_114 := (Finset.mem_filter.1 he).1
  obtain ⟨-, aux_sym_1945, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, aux_sym_9157⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.aux_sym_10325, M.aux_sym_4658 X n γ.1 q = 1 → (∀ x, M.Over x γ → x.aux_decl_218 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.aux_sym_2786 γ).1 (q * M.gen X γ ^ n) = M.aux_sym_4658 X n (S.aux_sym_2786 γ).1 q ∧
      γ.2.aux_sym_61 (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.aux_sym_61 (M.aux_sym_8801 X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.aux_sym_61 (M.aux_sym_8801 X n q γ.1 * S.gen γ ^ n) = (aux_decl_448 L (M.aux_sym_8801 X n q γ.1) + n • ((S.X γ.1).K + S.aux_sym_5043 γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, aux_sym_10939⟩ := aux_sym_8744 L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, AuxStruct121.aux_sym_4658] at h
    have aux_sym_6612 : M.aux_sym_8801 X n q γ.1 ≠ 0 := (hM.toAuxStruct159.aux_iff_lem_2068 h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.aux_iff_lem_967 q0).1 ((aux_iff_lem_444 cl).1 hq x)
    · rw [aux_sym_10939 h.le, cl.aux_sym_7194 _ _ _ _ _ (mul_ne_zero aux_sym_6612 (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.aux_sym_7194 _ _ _ _ _ aux_sym_6612 (zpow_ne_zero n (sg γ).1), γ.2.aux_eq_lem_11419 cl.aux_sym_7194 (sg γ).1, (sg γ).2,
        Finsupp.add_apply, aux_sym_171 cl.fld_2726 aux_sym_6612]
      rfl
  have aux_sym_4101 : ∀ q ∈ X.R n 0, ∀ γ ∉ S.aux_decl_114, M.aux_sym_4658 X n γ.1 q = 1 →
      0 ≤ (aux_decl_448 L (M.aux_sym_8801 X n q γ.1) + n • ((S.X γ.1).K + S.aux_sym_5043 γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨aux_sym_5336, aux_sym_5555, -, aux_sym_9236, aux_sym_4183⟩ := key q hq γ h
    rw [← aux_sym_4183, ← aux_sym_9236, ← γ.2.aux_iff_lem_967 ((hM.toAuxStruct159.aux_iff_lem_2068 aux_sym_5555.le).1 aux_sym_5555)]
    exact (hM.value γ _ ⟨aux_sym_5336, aux_sym_5555.le, by rw [S.aux_iff_lem_272.1 hγ]; exact aux_sym_5555.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.aux_decl_114, M.aux_sym_4658 X n γ.1 q = 1 →
      aux_sym_6360 (M.aux_sym_4658 X n (S.aux_sym_2786 γ).1 q) ≤ γ.2.aux_sym_61 (M.aux_sym_8801 X n q γ.1 * S.gen γ ^ n) * M.aux_sym_272 γ := fun q hq γ hγ h => by
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, -⟩ := key q hq γ h
    rw [← aux_sym_3657, ← aux_sym_9236]
    exact (K.aux_sym_766 L Ω F t ht X b S M hM.pre γ hγ _ aux_sym_5336 aux_sym_5555).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, AuxStruct121.aux_sym_4658] at h
  have aux_sym_6386 := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.aux_sym_4658 X n i q ≠ 0 := fun i => (map_ne_zero _).2 (aux_sym_6386 i)
  have main : aux_sym_6360 (M.aux_sym_4658 X n (S.aux_sym_3399 β).1 q) ≤ β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) * M.aux_decl_49 β := by
    obtain ⟨c, c0, hc⟩ := hM.ne_zero_of_valuation_nnreal_lem_5 (S.aux_sym_2786 β).1 (aux_sym_6386 _)
    replace hc : M.aux_sym_4658 X n (S.aux_sym_2786 β).1 (c • q) = 1 := by rwa [AuxStruct121.aux_sym_4658, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.aux_sym_1375.2 f1
    have g2 := (aux_sym_9157 _ g1).2 (Or.inr rfl)
    have hc' : M.aux_sym_4658 X n (S.aux_sym_2786 (S.aux_sym_3399 β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨aux_sym_5336, aux_sym_5555, -, aux_sym_9236, -⟩ := key q hq β h
    obtain ⟨-, aux_sym_1247, -, aux_sym_3490, aux_sym_10256⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.aux_sym_2786 β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.fld_450 L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ aux_sym_1247)
    have s2 := M.aux_le_lem_10130 cl (fun z => by simp [z] at aux_sym_5555) aux_sym_5336
    rw [AuxStruct121.aux_sym_4293, s1, if_pos hβ, one_smul, ← e, aux_sym_9236, aux_sym_3490, aux_sym_10256] at s2
    have aux_sym_7098 := SubmoduleNnrealNs2.aux_sym_105 (fun i => aux_decl_448 L (M.aux_sym_8801 X n (c • q) i) + n • ((S.X i).K + S.aux_sym_5043 i)) _ _ g2
      (fun z => f2 (S.aux_sym_9172 z)) (by
        rw [AuxNs84.aux_lem_25787, cl.fld_2902 _ _ (M.aux_sym_8801 X n _ _) ((hM.toAuxStruct159.aux_iff_lem_2068 hc.le).1 hc),
          AuxNs84.aux_lem_9692, ← AuxNs5357.d,
          (hB.2 _ (S.aux_sym_1375.2 hβ)).2 (by rw [S.aux_sym_5386]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 aux_sym_7858 => by
        simpa only [] using aux_sym_4101 _ hq' ε (fun z => ((aux_sym_9157 ε z).1 e1).elim e2 aux_sym_7858) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.aux_sym_61 (M.aux_sym_8801 X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have aux_sym_10146 := congrArg aux_sym_6360 hc
    rw [S.aux_sym_5386, (ln _ f1).2] at c2
    rw [aux_eq_lem_3380 hM, aux_lem_10854 (by simpa using c0) (v0 _)] at c2 aux_sym_10146
    rw [AuxStruct121.aux_decl_49]
    linarith [aux_sym_1385]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := aux_sym_4101 q hq _ hP h
    rw [Finsupp.add_apply, aux_sym_171 (f := M.aux_sym_8801 X n q _) cl.fld_2726 ((hM.toAuxStruct159.aux_iff_lem_2068 h.le).1 h)] at this
    simpa [aux_sym_1945, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.aux_sym_4658 X n i q) (Finset.mem_univ (S.aux_sym_3399 β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (iff_of_nnreal_lem_7 ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end aux_sym_5167.AuxNs6291.AuxNs6143
