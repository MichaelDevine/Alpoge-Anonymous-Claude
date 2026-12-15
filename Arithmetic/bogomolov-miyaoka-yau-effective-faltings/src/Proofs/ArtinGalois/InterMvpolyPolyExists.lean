import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace ArtinGaloisNs1706

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} [MatrixLinearNs232 Ω F] {t : Ω}

theorem mvpoly_poly_exists_lem_220 (k : ArtinGaloisNs206) (l : MatrixLinearStruct228) (ht : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S}
    (hM : CoreArithmeticNs2878 b.1 M) {β : S.CoreArithmeticNs3758} {x : Place Ω F} (hx : M.Over x β) {u : F} (h0 : u ≠ 0) (hu : u ∈ M.CoreArithmeticNs16 β)
    (hu' : u⁻¹ ∈ M.CoreArithmeticNs16 β) : x.nat_deg_exists_lem u = 0 ∧ b.1 (x.val u) = 1 := by
  obtain ⟨r1, -, -, r2⟩ := (l.rings L Ω F t ht X b S M hM).1 x
  obtain ⟨h1, h2⟩ := (r1 _).1 (r2 β hx u hu).1
  obtain ⟨h3, h4⟩ := (r1 _).1 (r2 β hx _ hu').1
  rw [x.matrix_linear_iff_lem_570 (inv_ne_zero h0), x.artin_galois_eq_lem_9850 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 h0] at h3
  have h5 : x.nat_deg_exists_lem u = 0 := by
    rw [x.matrix_linear_iff_lem_570 h0] at h1
    omega
  rw [x.abs_ne_zero_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem h0 h5, map_inv₀] at h4
  have core_arithmetic_eq_lem_23628 : b.1 (x.val u) ≠ 0 := (map_ne_zero _).2 ((x.core_arithmetic_iff_lem_16 k.polynomial_rings_mem_of_has_deriv_deriv_lem h0 h1).2 h5)
  exact ⟨h5, le_antisymm h2 ((inv_le_one₀ (pos_iff_ne_zero.2 core_arithmetic_eq_lem_23628)).1 h4)⟩

def tendstoCardNcardDef (M : ComplexAnalyticNs64 Ω F S) (b : Valuation Ω ℝ≥0) (G G' : S.CoreArithmeticNs3758 → F) (σ σ' : F) (β : S.CoreArithmeticNs3758) : ℝ :=
  ∑ x ∈ (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support with M.sp x = β,
    (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G) x * matrixLinearDef_900 (b (x.val (σ' / G' (M.sp x)))) -
      matrixLinearDef_900 (M.v β.1 σ' / artinGaloisDef_732 M G' β.1) * M.idealIdealDef Ω β (σ / G β)

variable (k : ArtinGaloisNs206) (l : MatrixLinearStruct228) (ht : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S}
  (hM : CoreArithmeticNs2878 b.1 M) {G G' : S.CoreArithmeticNs3758 → F} {σ σ' : F} (hG : AbsStruct16 M G) (hG' : AbsStruct16 M G') (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
include k l ht X hM hG hσ

theorem card_eq_lem_2 {β : S.CoreArithmeticNs3758} {x : Place Ω F} (hx : M.Over x β) : x.nat_deg_exists_lem (σ / G β) = (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G) x := by
  rw [x.sum_prod_ne_zero_lem_10 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 hσ (hG.ne β), Finsupp.add_apply, supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 hσ,
    (l.one L Ω F t ht X b S M hM G hG).1 x β hx, sub_eq_add_neg]

theorem matrix_linear_eq_lem_60 (T : ∀ i, Finset (Place L (S.K i)))
    (h1 : ∀ x ∈ (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support, M.sp x ∈ Finset.univ.sigma T)
    (h2 : ∀ i P, M.idealIdealDef Ω ⟨i, P⟩ (σ / G ⟨i, P⟩) ≠ 0 → P ∈ T i) :
    ∑ β ∈ Finset.univ.sigma T, tendstoCardNcardDef M b.1 G G' σ σ' β =
      (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).sum (fun x j => j * matrixLinearDef_900 (b.1 (x.val (σ' / G' (M.sp x))))) -
        ∑ i, matrixLinearDef_900 (M.v i σ' / artinGaloisDef_732 M G' i) * artinGaloisDef_464 M G i := by
  unfold tendstoCardNcardDef
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise_of_maps_to h1, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).2), finsum_eq_sum_of_support_subset (s := T i) _
    fun P hP => h2 i P hP]
  simp [Finset.mul_sum]

include hG' hσ'

theorem artin_galois_mem_lem_1152 (hd : ∀ x, (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G) x = 0 ∨ (core_arithmetic_eq_lem_300 Ω σ' + log_height_le_lem_26 M G') x = 0) (β : S.CoreArithmeticNs3758) :
    sumDef_500 M b.1 β (σ / G β) (σ' / G' β) =
      tendstoCardNcardDef M b.1 G G' σ σ' β + if β ∈ S.convexMeasureDef_14 then tendstoCardNcardDef M b.1 G G' σ σ' (S.matrix_linear_eq_lem_3368 β) else 0 := by
  have hV := k.artin_galois_prop_lem_12 ht hM
  obtain ⟨-, g2, -⟩ := l.one L Ω F t ht X b S M hM G hG
  obtain ⟨-, h_eq_hyp_9582, -⟩ := l.one L Ω F t ht X b S M hM G' hG'
  have h1 : ∑ᶠ (x) (_ : M.Over x β), (x.nat_deg_exists_lem (σ / G β) : ℝ) * matrixLinearDef_900 (b.1 (x.val (σ' / G' β))) =
      ∑ x ∈ (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support with M.Over x β,
        (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G) x * matrixLinearDef_900 (b.1 (x.val (σ' / G' (M.sp x)))) := by
    rw [finsum_cond_eq_sum_of_cond_iff _ (p := fun x => M.Over x β)
      (t := (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support.filter fun x => M.Over x β)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hx⟩ := Finset.mem_filter.1 hx
      have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx1)
      rw [card_eq_lem_2 k l ht X hM hG hσ hx]
      rcases hx with h | h
      · rw [h]
      · have hx : M.Over x β := Or.inr h
        have hA := artin_galois_eq_lem_9582 k.polynomial_rings_mem_of_has_deriv_deriv_lem b.1 x
        obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := mvpoly_poly_exists_lem_220 k l ht X hM hx (div_ne_zero (hG'.ne _) (hG'.ne _)) (hG'.matrix_linear_eq_lem_3368 β) (by
          have := hG'.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)
          rwa [S.prop_fld_1118, M.artin_galois_iff_lem_772, ← inv_div] at this)
        have wittMvpolyPolyDef_84 := hA.core_arithmetic_eq_lem_300 (hG'.ne (S.matrix_linear_eq_lem_3368 β)) (hG'.ne β)
        rw [artin_galois_eq_lem_4442 _ u1, core_arithmetic_eq_lem_20322, matrix_linear_eq_zero_lem_146] at wittMvpolyPolyDef_84
        rw [← artin_galois_eq_lem_4442 _ ((card_eq_lem_2 k l ht X hM hG' hσ' hx).trans h0),
          ← artin_galois_eq_lem_4442 _ ((card_eq_lem_2 k l ht X hM hG' hσ' (M.core_arithmetic_iff_lem_880 x)).trans h0), hA.core_arithmetic_eq_lem_300 hσ' (hG'.ne _),
          hA.core_arithmetic_eq_lem_300 hσ' (hG'.ne _), h]
        congr 1
        linarith
    · intro x hx
      refine ⟨fun h => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => hx ?_, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
      simp [card_eq_lem_2 k l ht X hM hG hσ h, h0]
  unfold sumDef_500 tendstoCardNcardDef
  rw [h1, map_div₀, map_div₀, ← (h_eq_hyp_9582 β).2.2.1, ← (h_eq_hyp_9582 β).2.2.2]
  by_cases hβ : β ∈ S.convexMeasureDef_14
  · have polynomial_rings_eq_lem_5442 : ArtinGaloisNs2252 fun a => (M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) a : ℝ) := fun a a' ha ha' => by simp [hV.matrix_eq_lem_2122 _ a a' ha ha']
    have h2 : (M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (σ / G β) : ℝ) = M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) (σ / G (S.matrix_linear_eq_lem_3368 β)) := by
      have e1 := polynomial_rings_eq_lem_5442.core_arithmetic_eq_lem_300 hσ (hG.ne β)
      have e2 := polynomial_rings_eq_lem_5442.core_arithmetic_eq_lem_300 hσ (hG.ne (S.matrix_linear_eq_lem_3368 β))
      have matrix_linear_eq_lem_9940 := neg_injective ((g2 β).2.1.symm.trans (g2 (S.matrix_linear_eq_lem_3368 β)).1)
      rw [e1, e2, matrix_linear_eq_lem_9940]
    rw [if_pos hβ, if_pos hβ, h2]
    rw [show ((core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support.filter fun x => M.Over x β) =
      ((core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support.filter fun x => M.sp x = β) ∪
        (core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support.filter fun x => M.sp x = S.matrix_linear_eq_lem_3368 β by
          ext x; simp only [Finset.mem_filter, Finset.mem_union]; exact and_or_left,
      Finset.sum_union (Finset.disjoint_filter.2 fun x _ h h' => S.inj_iff_lem_34.1 hβ                 (h'.symm.trans h))]
    ring
  · rw [if_neg hβ, if_neg hβ]
    simp only [ComplexAnalyticNs64.Over, S.core_arithmetic_iff_lem_156.1 hβ, or_self]
    ring

end ArtinGaloisNs1706

theorem artin_galois_eq_lem_5670 : IsArtinGaloisEqPred376 := by
  intro k l hS L Ω F _ _ _ _ _ _ t ht X b S M hM G G' σ σ' hG hG' hσ hσ' hd
  let T₀ : Finset S.CoreArithmeticNs3758 := S.convexMeasureDef_14 ∪ ((core_arithmetic_eq_lem_300 Ω σ + log_height_le_lem_26 M G).support ∪ (core_arithmetic_eq_lem_300 Ω σ' + log_height_le_lem_26 M G').support).image M.sp
  let T : ∀ i, Finset (Place L (S.K i)) := fun i => T₀.preimage (fun P => (⟨i, P⟩ : S.CoreArithmeticNs3758))
    (sigma_mk_injective (β := fun i => Place L (S.K i))).injOn ∪
    (((l.deg L Ω F t ht X b S M hM G hG).2.1 σ hσ i).1.toFinset ∪
      ((l.deg L Ω F t ht X b S M hM G' hG').2.1 σ' hσ' i).1.toFinset)
  have hT : T₀ ⊆ Finset.univ.sigma T := fun β hβ =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_preimage.2 hβ)⟩
  have e1 := ArtinGaloisNs1706.matrix_linear_eq_lem_60 (G' := G') (σ' := σ') k l ht X hM hG hσ T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))
  have e2 := ArtinGaloisNs1706.matrix_linear_eq_lem_60 (G' := G) (σ' := σ) k l ht X hM hG' hσ' T
    (fun x hx => hT (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hx))))
    fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
  have matrix_linear_eq_lem_9940 : ∀ β, _ := fun β => ((ArtinGaloisNs1706.artin_galois_mem_lem_1152 k l ht X hM hG hG' hσ hσ' hd β).symm.trans
    (hS L Ω F t ht X b S M hM β _ _ (div_ne_zero hσ (hG.ne β)) (div_ne_zero hσ' (hG'.ne β)) fun x hx => by
      rw [ArtinGaloisNs1706.card_eq_lem_2 k l ht X hM hG hσ hx, ArtinGaloisNs1706.card_eq_lem_2 k l ht X hM hG' hσ' hx]
      exact hd x)).trans (ArtinGaloisNs1706.artin_galois_mem_lem_1152 k l ht X hM hG' hG hσ' hσ (fun x => (hd x).symm) β)
  have matrix_linear_eq_lem_662 : ∑ β ∈ Finset.univ.sigma T, (ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G G' σ σ' β - ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G' G σ' σ β) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_union_left.trans hT) fun β _ hβ => by
      have := matrix_linear_eq_lem_9940 β
      rw [if_neg hβ, if_neg hβ] at this
      linarith]
    have h1 := S.sum_mem_lem_366 fun β => ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G G' σ σ' β - ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G' G σ' σ β
    have h2 : ∑ β ∈ S.convexMeasureDef_14, ((ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G G' σ σ' β - ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G' G σ' σ β) +
        (ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G G' σ σ' (S.matrix_linear_eq_lem_3368 β) - ArtinGaloisNs1706.tendstoCardNcardDef M b.1 G' G σ' σ (S.matrix_linear_eq_lem_3368 β))) = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have := matrix_linear_eq_lem_9940 β
        rw [if_pos hβ, if_pos hβ] at this
        linarith
    rw [Finset.sum_add_distrib, h1] at h2
    linarith
  rw [Finset.sum_sub_distrib, e1, e2] at matrix_linear_eq_lem_662
  unfold tensorLiouvilleDef_8
  linarith

end Arithmetic2.Parshin.Inter
