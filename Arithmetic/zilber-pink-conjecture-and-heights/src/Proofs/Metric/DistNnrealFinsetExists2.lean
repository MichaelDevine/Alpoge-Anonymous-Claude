module

public import Proofs.Metric.DistNnrealLe17
public import Proofs.Metric.DistNnreal7
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Finset.FinsetMod37
public import Proofs.Measure.MeasureSubgroupFilter6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

theorem finset_exists_lem_10 {p : aux_sym_1917 aux_sym_247} {I : Finset aux_sym_247} (hp : p.AuxNs6217 I) (J B : Finset aux_sym_247) (hIB : I ⊆ B) :
    ∃ (g : auxDef_4947) (J' : Finset aux_sym_247), Disjoint J' (B ∪ J) ∧ Renaming g.1 (J ∪ J') ∧
      (p.move g.1).AuxNs6217 ((I \ J) ∪ J') := by
  obtain ⟨σ, hσ1, -, hd, hfix⟩ := AuxNs1985.aux_eq_lem_272 J B
  have hs : ∀ n, AuxClass.size (σ n) = AuxClass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hσ1]
  have h_step_55918 : Renaming (AuxNs1985.auxDef_7825 σ hs) (J ∪ J.image σ) := AuxNs1985.of_finset_lem_139 hs hfix
  refine ⟨⟨AuxNs1985.auxDef_7825 σ hs, show AuxNs4763 _ from ⟨_, h_step_55918⟩⟩, J.image σ, hd, h_step_55918, ?_⟩
  have aux_sym_4717 := hp.move (AuxNs1985.eq_of_finset_lem_416 hs I) (AuxNs1985.eq_of_finset_lem_197 hs I)
  refine aux_sym_4717.aux_lem_256 ?_
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨n, hnI, rfl⟩ := hm
  by_cases h_step_15334 : n ∈ J
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ h_step_15334)
  · have hn' : n ∉ J.image σ := fun h =>
      Finset.disjoint_left.mp hd h (Finset.mem_union_left _ (hIB hnI))
    rw [hfix n (by simp [h_step_15334, hn'])]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hnI, h_step_15334⟩)

variable {A : aux_sym_279}

theorem le_of_finset_lem_13 (hI : distDef_18 A) (ℓ : Nat.Primes) {I₀ aux_sym_1681 : Finset aux_sym_247} (hd : Disjoint I₀ aux_sym_1681)
    {p : aux_sym_1917 aux_sym_247} (hp : p.AuxNs392) (hu : AuxNs6681 I₀ (A.F p)) {x : A.M.F} (hx : AuxNs6681 aux_sym_1681 x)
    (hx0 : x.aux_sym_181 = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).aux_sym_344 x) ≤ 0 := by
  obtain ⟨I, hpI⟩ := hp
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := finset_exists_lem_10 hpI (I \ I₀) (I ∪ I₀ ∪ aux_sym_1681) (fun n hn => by simp [hn])
  have h_step_12470 : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have h_step_27014 : Disjoint T' aux_sym_1681 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : A.F (p.move g₀.1) = A.F p := by
    have h1 : g₀ • A.F p = A.F p :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, h_step_12470.symm⟩)
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_11722 _ _ ⟨I, hpI⟩] at h1
    exact h1
  set p₂ := p.move g₀.1 with h_step_8388
  set I₂ := (I \ (I \ I₀)) ∪ T' with h_step_45021
  have hI₂ : Disjoint I₂ aux_sym_1681 := by
    refine Finset.disjoint_union_left.mpr ⟨?_, h_step_27014⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have h_step_15216 : p₂.AuxNs392 := ⟨I₂, hp₂⟩
  have hvol : (A.pl ℓ).aux_sym_10069 ((A.pl ℓ).aux_sym_344 x) = 0 := ((A.pl ℓ).dist_nnreal_eq_zero_lem x x).2.1
  set β := (A.pl ℓ).b (A.F p) ((A.pl ℓ).aux_sym_344 x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : aux_sym_1917 aux_sym_247) (K : Finset aux_sym_247), q.AuxNs6217 K ∧ Disjoint K aux_sym_1681 ∧
      aux_sym_2804 (A.F q) ^ 2 = N * aux_sym_2804 (A.F p) ^ 2 ∧ (N : ℝ) * β ≤ (A.pl ℓ).b (A.F q) ((A.pl ℓ).aux_sym_344 x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, h_step_26473, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := finset_exists_lem_10 hp₂ I₂ (I₂ ∪ K ∪ aux_sym_1681) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).AuxNs6217 J' := hp₃.aux_lem_256 (by intro n hn; simp at hn ⊢; tauto)
      have h_step_56178 : Disjoint J' aux_sym_1681 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have h_step_14474 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, h_step_56178.symm⟩)
      have hu' : A.F (p₂.move g.1) = g • A.F p := by
        rw [← hF, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_11722 _ _ h_step_15216]
      have h_step_38416 : q.AuxNs392 := ⟨K, h_step_26473⟩
      have h_step_41136 : (p₂.move g.1).AuxNs392 := ⟨J', hp₃'⟩
      have aux_sym_2439 : (A.F q).aux_sym_181 = 0 := (A.toAuxStruct53.aux_eq_zero_lem_665 h_step_38416).1
      have h_step_19278 : (A.F (p₂.move g.1)).aux_sym_181 = 0 := (A.toAuxStruct53.aux_eq_zero_lem_665 h_step_41136).1
      have h_step_27217 : aux_sym_2804 (A.F (p₂.move g.1)) = aux_sym_2804 (A.F p) := by
        rw [(A.toAuxStruct53.aux_eq_zero_lem_665 h_step_41136).2, aux_sym_1917.AuxNs392.norm_eq_lem_67 h_step_15216 (show AuxNs4763 g.1 from g.2),
          ← (A.toAuxStruct53.aux_eq_zero_lem_665 h_step_15216).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', h_step_26473.add hp₃' h_step_14474, Finset.disjoint_union_left.mpr ⟨hK, h_step_56178⟩, ?_, ?_⟩
      · rw [A.toAuxStruct53.add K J' q _ h_step_26473 hp₃' h_step_14474, aux_eq_lem_15214, A.toAuxStruct53.eq_zero_of_finset_lem_58 h_step_26473 hp₃' h_step_14474, hn,
          h_step_27217]
        push_cast
        ring
      · rw [A.toAuxStruct53.add K J' q _ h_step_26473 hp₃' h_step_14474]
        have hiso : ∀ t : ℝ≥0, dist ((A.pl ℓ).aux_sym_344 (t • A.F q)) ((A.pl ℓ).aux_sym_344 (t • A.F (p₂.move g.1))) =
            t * dist (A.F q) (A.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((A.pl ℓ).dist_nnreal_eq_zero_lem (A.F q) (A.F q)).2.2.2.1,
              ((A.pl ℓ).dist_nnreal_eq_zero_lem (A.F (p₂.move g.1)) (A.F q)).2.2.2.1]
            simp
          · have h_step_12154 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := A.toAuxStruct53.scale t q ht h_step_38416
            have aux_sym_10045 := A.toAuxStruct53.scale t (p₂.move g.1) ht h_step_41136
            have hqs : (q.aux_sym_226 t).AuxNs392 := ⟨K, h_step_26473.aux_sym_226 h_step_12154⟩
            have hus : ((p₂.move g.1).aux_sym_226 t).AuxNs392 := ⟨J', hp₃'.aux_sym_226 h_step_12154⟩
            rw [← hsq, ← aux_sym_10045, hI ℓ _ _ hqs hus, aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 hqs).1,
              aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 hus).1, hsq, aux_sym_10045, aux_sym_10020.dist_eq_of_nnreal_lem]
        have aux_sym_903 := le_of_dist_nnreal_lem_14 (A.pl ℓ) aux_sym_2439 h_step_19278 hiso hvol
        have hb' : (A.pl ℓ).b (A.F (p₂.move g.1)) ((A.pl ℓ).aux_sym_344 x) = β := by
          have e1 := (aux_sym_279.aux_eq_lem_8588 (A := A) ℓ g x (A.F p) ((A.pl ℓ).aux_sym_344 x))
          rw [hu', AuxStruct53.aux_eq_lem_22]
          conv_lhs => rw [← hgx, AuxStruct53.aux_eq_lem_22, e1.1, e1.2]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := aux_sym_2804 (A.F p) * aux_sym_2804 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (aux_sym_6881 _) (aux_sym_6881 _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have h_step_6384 : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, h_step_26473, -, hn, hb⟩ := key N hN1
  have aux_sym_2439 : (A.F q).aux_sym_181 = 0 := (A.toAuxStruct53.aux_eq_zero_lem_665 ⟨K, h_step_26473⟩).1
  have habs := (A.pl ℓ).dist_le_lem_175 (A.F q) ((A.pl ℓ).aux_sym_344 x)
  rw [(A.pl ℓ).dist_eq_lem_21, aux_eq_lem_12444 aux_sym_2439, aux_eq_lem_12444 hx0] at habs
  have h1 : (N : ℝ) * β ≤ aux_sym_2804 (A.F q) * aux_sym_2804 x := hb.trans (le_abs_self _ |>.trans habs)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (aux_sym_2804 (A.F q) * aux_sym_2804 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h_step_7190.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * aux_sym_2804 (A.F p) ^ 2 * aux_sym_2804 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this h_step_7190
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at h_step_6384
  linarith

theorem aux_le_lem_6679 (hI : distDef_18 A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep Z Z') {p : aux_sym_1917 aux_sym_247} (hp : p.AuxNs392) (hu : aux_sym_34 Z (A.F p)) {x : A.M.F} (hx : aux_sym_34 Z' x)
    (hx0 : x.aux_sym_181 = 0) : (A.pl ℓ).b (A.F p) ((A.pl ℓ).aux_sym_344 x) ≤ 0 := by
  classical
  obtain ⟨B, h_step_10233, h_step_53083⟩ := aux_sym_5944.aux_lem_17258
  have hon := aux_sym_1069.aux_lem_12206 h_step_10233 B.g⁻¹
  have hoff := aux_sym_1069.aux_lem_32473 h_step_53083 B.g⁻¹
  rw [aux_sym_1069.aux_eq_lem_16123] at hon hoff
  have h_step_32633 : DependsOn (aux_decl_574 B.g⁻¹ Z) (B.I : Set aux_sym_247) := by
    rw [iff_of_finset_lem_54]
    simpa [aux_sym_788.auxDef_12924, aux_sym_788.aux_sym_353, aux_sym_788.aux_decl_51, aux_sym_384.aux_sym_7508, aux_sym_384.aux_eq_lem_3549] using hon
  obtain ⟨J, aux_sym_5952⟩ := hoff.1
  have h_step_22888 : aux_sym_90 B.I ≤ Setoid.ker (aux_decl_574 B.g⁻¹ Z') := by
    simpa [aux_sym_788.auxDef_7216, aux_sym_788.aux_sym_5928, aux_sym_788.aux_decl_51, aux_sym_384.aux_eq_lem_3549] using hoff.2
  have h_step_4003 : DependsOn (aux_decl_574 B.g⁻¹ Z') ((J \ B.I : Finset aux_sym_247) : Set aux_sym_247) := by
    intro ω ω' hω
    let h_step_19949 : aux_sym_1797 := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : aux_decl_574 B.g⁻¹ Z' h_step_19949 = aux_decl_574 B.g⁻¹ Z' ω :=
      h_step_22888 (show (fun n : {n // n ∉ B.I} => h_step_19949 n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [h_step_19949, n.2])
    have h2 : aux_decl_574 B.g⁻¹ Z' h_step_19949 = aux_decl_574 B.g⁻¹ Z' ω' := aux_sym_5952 (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [h_step_19949, hnI]
      · simp only [h_step_19949, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : AuxNs6681 B.I (B.g⁻¹ • A.F p) := (hu.smul B.g⁻¹).aux_sym_7447 h_step_32633
  have hx₁ : AuxNs6681 (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).aux_sym_7447 h_step_4003
  have hF : B.g⁻¹ • A.F p = A.F (p.move (B.g⁻¹).1) := by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_11722 _ _ hp]
  rw [hF] at hu₁
  have h_step_28589 : (B.g⁻¹ • x).aux_sym_181 = 0 := by rw [(aux_eq_lem_2011 (W := A.toAuxStruct53) B.g⁻¹ x).2, hx0]
  have hb := le_of_finset_lem_13 hI ℓ Finset.disjoint_sdiff (hp.move (show AuxNs4763 (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ h_step_28589
  rw [← hF, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, (aux_sym_279.aux_eq_lem_8588 (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).aux_sym_344 x)).1,
    (aux_sym_279.aux_eq_lem_8588 (A := A) ℓ B.g⁻¹ x (A.F p) ((A.pl ℓ).aux_sym_344 x)).2] at hb
  exact hb

end aux_sym_9833
