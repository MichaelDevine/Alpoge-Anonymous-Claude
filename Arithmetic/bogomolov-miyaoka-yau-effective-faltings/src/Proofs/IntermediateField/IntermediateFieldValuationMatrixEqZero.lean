import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace AuxNs3766

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} [AuxNs699 Ω F] {t : Ω}

theorem aux_lem_24957 (k : AuxStruct41) (l : AuxStruct222) (ht : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S}
    (hM : AuxNs4937 b.1 M) {β : S.aux_sym_10325} {x : aux_sym_9762 Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.AuxStruct4 β)
    (hu' : u⁻¹ ∈ M.AuxStruct4 β) : x.aux_sym_61 u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.aux_iff_lem_967 (inv_ne_zero h0), x.aux_eq_lem_15486 k.aux_sym_5632.aux_sym_7194 h0] at h3
  have h5 : x.aux_sym_61 u = 0 := by
    rw [x.aux_iff_lem_967 h0] at h1
    omega
  rw [x.aux_sym_63 k.aux_sym_5632 h0 h5, map_inv₀] at h4
  have aux_sym_10106 : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.aux_iff_lem_31 k.aux_sym_5632 h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 aux_sym_10106)).1 h4)⟩

def aux_sym_182 (M : AuxStruct121 Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.aux_sym_10325 → F) (σ σ' : F) (β : S.aux_sym_10325) : ℝ :=
  ∑ x ∈ (aux_decl_448 Ω σ + aux_sym_2075 M G).support with M.sp x = β,
    (aux_decl_448 Ω σ + aux_sym_2075 M G) x * aux_sym_6360 (b (x.val (σ' / G' (M.sp x)))) -
      aux_sym_6360 (M.v β.1 σ' / nnrealISupDef M G' β.1) * M.aux_sym_120 Ω β (σ / G β)

variable (k : AuxStruct41) (l : AuxStruct222) (ht : AuxNs311 L t) (X : Frame Ω F) {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S}
  (hM : AuxNs4937 b.1 M) {G G' : S.aux_sym_10325 → F} {σ σ' : F} (hG : AuxStruct59 M G) (hG' : AuxStruct59 M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem aux_lem_198 {β : S.aux_sym_10325} {x : aux_sym_9762 Ω F} (hx : M.Over x β) : x.aux_sym_61 (σ / G β) = (aux_decl_448 Ω σ + aux_sym_2075 M G) x := by
  rw [x.aux_eq_lem_10546 k.aux_sym_5632.aux_sym_7194 hσ (hG.ne β), Finsupp.add_apply, aux_sym_171 k.aux_sym_5632.fld_2726 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem aux_sym_134 (T : ∀ i, Finset (aux_sym_9762 L (S.K i)))
    (h1 : ∀ x ∈ (aux_decl_448 Ω σ + aux_sym_2075 M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.aux_sym_120 Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, aux_sym_182 M b.1 G G' σ σ' β =
      (aux_decl_448 Ω σ + aux_sym_2075 M G).sum (fun x j => j * aux_sym_6360 (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, aux_sym_6360 (M.v i σ' / nnrealISupDef M G' i) * auxDef_3817 M G i := by
  unfold aux_sym_182
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem aux_mem_lem_2284 (hd : ∀ x, (aux_decl_448 Ω σ + aux_sym_2075 M G) x = 0 ∨ (aux_decl_448 Ω σ' + aux_sym_2075 M G') x = 0) (β : S.aux_sym_10325) :
    aux_decl_871 M b.1 β (σ / G β) (σ' / G' β) =
      aux_sym_182 M b.1 G G' σ σ' β + if β ∈ S.aux_decl_114 then aux_sym_182 M b.1 G G' σ σ' (S.aux_sym_2786 β) else 0 := by
  have hV := k.aux_decl_222 ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, h_step_54695, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.aux_sym_61 (σ / G β) : ℝ) * aux_sym_6360 (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (aux_decl_448 Ω σ + aux_sym_2075 M G).support with M.Over x β,
        (aux_decl_448 Ω σ + aux_sym_2075 M G) x * aux_sym_6360 (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (aux_decl_448 Ω σ + aux_sym_2075 M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [aux_lem_198 k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := of_valuation_nnreal_lem_14 k.aux_sym_5632 b.1 x
        obtain ⟨u1, aux_sym_8753⟩ := aux_lem_24957 k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.aux_sym_2786 β) (by
          have := hG'.aux_sym_2786 (S.aux_sym_2786 β)
          rwa [S.aux_sym_5386, M.aux_lem_29337, ← inv_div] at this)
        have aux_sym_10939 := hA.aux_decl_448 (hG'.ne (S.aux_sym_2786 β)) (hG'.ne β)
        rw [eq_of_valuation_nnreal_lem_15 _ u1, aux_sym_8753, aux_sym_1385] at aux_sym_10939
        rw [← eq_of_valuation_nnreal_lem_15 _ ((aux_lem_198 k l ht X hM hG' hσ' hx).trans h0),
          ← eq_of_valuation_nnreal_lem_15 _ ((aux_lem_198 k l ht X hM hG' hσ' (M.aux_sym_9276 x)).trans h0), hA.aux_decl_448 hσ' (hG'.ne _),
          hA.aux_decl_448 hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [aux_lem_198 k l ht X hM hG hσ h, h0]
  unfold aux_decl_871 aux_sym_182
  rw [h1, map_div₀, map_div₀, ← (h_step_54695 β).2.2.1, ← (h_step_54695 β).2.2.2]
  by_cases hβ : β ∈ S.aux_decl_114
  · have aux_sym_8119 : AuxNs4922 fun a => (M.aux_sym_120 Ω (S.aux_sym_2786 β) a : ℝ) := fun a a' ha ha' => by simp [hV.aux_sym_7718 _ a a' ha ha']
    have h2 : (M.aux_sym_120 Ω (S.aux_sym_2786 β) (σ / G β) : ℝ) = M.aux_sym_120 Ω (S.aux_sym_2786 β) (σ / G (S.aux_sym_2786 β)) := by
      have e1 := aux_sym_8119.aux_decl_448 hσ (hG.ne β)
      have e2 := aux_sym_8119.aux_decl_448 hσ (hG.ne (S.aux_sym_2786 β))
      have aux_sym_7858 := neg_injective ((g2 β).2.1.symm.trans (g2 (S.aux_sym_2786 β)).1)
      rw [e1, e2, aux_sym_7858]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((aux_decl_448 Ω σ + aux_sym_2075 M G).support.filter fun x => M.Over x β) =
      ((aux_decl_448 Ω σ + aux_sym_2075 M G).support.filter fun x => M.sp x = β) ∪
        (aux_decl_448 Ω σ + aux_sym_2075 M G).support.filter fun x => M.sp x = S.aux_sym_2786 β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.aux_iff_lem_1779.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [AuxStruct121.Over, S.aux_iff_lem_272.1 hβ, or_self]
    ring

end AuxNs3766

theorem aux_sym_6120 : auxDef_2478 := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.aux_sym_10325 := S.aux_decl_114 ∪ ((aux_decl_448 Ω σ + aux_sym_2075 M G).support ∪ (aux_decl_448 Ω σ' + aux_sym_2075 M G').support).image M.sp
  let T : ∀ i, Finset (aux_sym_9762 L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.aux_sym_10325))
    (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := AuxNs3766.aux_sym_134 (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := AuxNs3766.aux_sym_134 (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have aux_sym_7858 : ∀ β, _ := fun β => ((AuxNs3766.aux_mem_lem_2284 k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [AuxNs3766.aux_lem_198 k l ht X hM hG hσ hx, AuxNs3766.aux_lem_198 k l ht X hM hG' hσ' hx]
      exact hd x)).trans (AuxNs3766.aux_mem_lem_2284 k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have aux_sym_755 : ∑ β ∈ Finset.univ.sigma T, (AuxNs3766.aux_sym_182 M b.1 G G' σ σ' β - AuxNs3766.aux_sym_182 M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := aux_sym_7858 β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.sum_eq_lem_145 fun β => AuxNs3766.aux_sym_182 M b.1 G G' σ σ' β - AuxNs3766.aux_sym_182 M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.aux_decl_114, ((AuxNs3766.aux_sym_182 M b.1 G G' σ σ' β - AuxNs3766.aux_sym_182 M b.1 G' G σ' σ β) +
        (AuxNs3766.aux_sym_182 M b.1 G G' σ σ' (S.aux_sym_2786 β) - AuxNs3766.aux_sym_182 M b.1 G' G σ' σ (S.aux_sym_2786 β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := aux_sym_7858 β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at aux_sym_755
  unfold aux_sym_243
  linarith

end aux_sym_5167.AuxNs6225.Inter
