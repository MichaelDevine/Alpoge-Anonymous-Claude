import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_4579

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem sum_eq_lem_577 {k K : Type} [Field k] [Field K] [Algebra k K] (D : AuxNs84 k K) :
    ∑ᶠ P, D P = D.aux_sym_377 := by
  rw [finsum_eq_sum_of_support_subset (s := D.support) _ (by intro P hP; simpa using hP)]
  rfl

theorem eq_of_valuation_nnreal_lem_3 {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {V : AuxStruct285 F S} (hK : V.AuxStruct41 b) (β : S.aux_sym_10325)
    {a g : F} (ha : a ≠ 0) (hg : g ≠ 0) : V.aux_sym_120 Ω β (a / g) = V.aux_sym_120 Ω β a - V.aux_sym_120 Ω β g := by
  have h1 : V.aux_sym_120 Ω β (1 : F) = 0 := by
    simpa using hK.aux_sym_5399 β 1 one_ne_zero
  have h2 := hK.aux_sym_7718 β g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, h1] at h2
  rw [div_eq_mul_inv, hK.aux_sym_7718 β a g⁻¹ ha (inv_ne_zero hg)]
  omega

end aux_sym_4579

theorem aux_sym_4579 : auxDef_11491 := by
  intro k h_step_42898 h_step_17529 L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  obtain ⟨h_step_33471, h_step_4870, h_step_28141, -⟩ := h_step_17529 L Ω F t ht X b S M hM G hG
  have hK : M.toAuxStruct285.AuxStruct41 b.1 := k.aux_decl_222 ht hM
  have hC := k.aux_sym_5632
  have two : ∀ φ, φ ≠ 0 → ∀ i, {P | M.aux_sym_120 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧
      ∑ᶠ P, M.aux_sym_120 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = auxDef_3817 M G i := by
    intro φ hφ i
    obtain ⟨c, hc⟩ := hK.scale i φ hφ
    have hg : M.red i (c • φ) ≠ 0 := by
      intro h0
      have := (hM.aux_sym_2057 i (c • φ) hc.le).mp h0
      rw [hc] at this
      exact lt_irrefl _ this
    have e : (fun P => M.aux_sym_120 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩)) = ⇑(aux_decl_448 L (M.red i (c • φ)) + auxDef_3210 M G i) := by
      funext P
      rw [aux_sym_4579.eq_of_valuation_nnreal_lem_3 hK _ hφ (hG.ne _), hK.aux_sym_7887 ⟨i, P⟩ φ c hc, Finsupp.add_apply,
        aux_sym_171 hC.fld_2726 hg, (h_step_4870 ⟨i, P⟩).1]
      simp only
      ring
    refine ⟨?_, ?_⟩
    · have := (aux_decl_448 L (M.red i (c • φ)) + auxDef_3210 M G i).finite_support
      refine this.subset fun P hP => ?_
      have h' := congrFun e P
      simp only [Set.mem_setOf_eq] at hP
      simp only [Function.mem_support]
      rw [← h']
      exact hP
    · rw [e, aux_sym_4579.sum_eq_lem_577, AuxNs84.aux_lem_25787, hC.fld_2902 L _ _ hg, zero_add]
      rfl
  have star : ∀ β : S.aux_sym_10325,
      M.aux_sym_347 β (aux_sym_2075 M G) + (if β ∈ S.aux_decl_114 then M.aux_sym_347 (S.aux_sym_2786 β) (aux_sym_2075 M G) else 0) =
      auxDef_3210 M G β.1 β.2 + (if β ∈ S.aux_decl_114 then auxDef_3210 M G (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 else 0) := by
    intro β
    rw [← M.sum_eq_lem_873 (aux_sym_2075 M G) β]
    have e1 : ∑ᶠ (x) (_ : M.Over x β), aux_sym_2075 M G x = ∑ᶠ (x) (_ : M.Over x β), -x.aux_sym_61 (G β) :=
      finsum_congr fun x => finsum_congr fun hx => h_step_33471 x β hx
    rw [e1]
    simp_rw [finsum_neg_distrib]
    rw [k.AuxNs336 ht hM β (hG.ne β), (h_step_4870 β).1, (h_step_4870 β).2.1]
    split_ifs <;> ring
  have one : (aux_sym_2075 M G).aux_sym_377 = ∑ i, auxDef_3817 M G i := by
    set T : Finset S.aux_sym_10325 := S.aux_decl_114 ∪ (aux_sym_2075 M G).support.image M.sp ∪
      Finset.univ.sigma fun i => (auxDef_3210 M G i).support with hT
    have h1 : (aux_sym_2075 M G).aux_sym_377 = ∑ β ∈ T, M.aux_sym_347 β (aux_sym_2075 M G) :=
      M.sum_eq_of_finset_lem_56 _ T fun x hx => by
        rw [hT]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have h2 : ∑ i, auxDef_3817 M G i = ∑ β ∈ T, auxDef_3210 M G β.1 β.2 :=
      S.sum_eq_of_finset_lem_35 (auxDef_3210 M G) T fun i P hP => by
        rw [hT]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finsupp.mem_support_iff.mpr hP⟩)
    have hsub : S.aux_decl_114 ⊆ T := by
      rw [hT]; exact Finset.subset_union_left.trans Finset.subset_union_left
    rw [h1, h2, ← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := fun β => auxDef_3210 M G β.1 β.2)]
    have ho : ∑ β ∈ T \ S.aux_decl_114, M.aux_sym_347 β (aux_sym_2075 M G) = ∑ β ∈ T \ S.aux_decl_114, auxDef_3210 M G β.1 β.2 := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_neg (Finset.mem_sdiff.mp hβ).2, add_zero] at this
      exact this
    have hn : ∑ β ∈ S.aux_decl_114, (M.aux_sym_347 β (aux_sym_2075 M G) + M.aux_sym_347 (S.aux_sym_2786 β) (aux_sym_2075 M G)) =
        ∑ β ∈ S.aux_decl_114, (auxDef_3210 M G β.1 β.2 + auxDef_3210 M G (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2) := by
      refine Finset.sum_congr rfl fun β hβ => ?_
      have := star β
      simp only [if_pos hβ] at this
      exact this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      S.sum_eq_lem_145 (fun β => M.aux_sym_347 β (aux_sym_2075 M G)),
      S.sum_eq_lem_145 (fun β => auxDef_3210 M G β.1 β.2)] at hn
    rw [ho]
    simp only at hn ⊢
    omega
  refine ⟨one, two, ?_⟩
  intro φ hφ i aux_sym_6589
  have h_step_1004 : φ ≠ 0 := by
    rintro rfl
    rw [map_zero] at aux_sym_6589
    exact h_step_28141 i aux_sym_6589.symm
  rw [← (two φ h_step_1004 i).2]
  refine finsum_nonneg fun P => ?_
  set β : S.aux_sym_10325 := ⟨i, P⟩ with hβ
  have hO : φ / G β ∈ M.AuxStruct4 β := hφ β
  have hv1 : M.v β.1 (φ / G β) = 1 := by
    rw [map_div₀, ← (h_step_4870 β).2.2.1]
    simp only [hβ]
    rw [aux_sym_6589]
    exact div_self (h_step_28141 i)
  have aux_sym_8119 : M.aux_sym_120 Ω β (φ / G β) = β.2.aux_sym_61 (M.red β.1 (φ / G β)) := by
    have := hK.aux_sym_7887 β (φ / G β) 1 (by rw [one_smul]; exact hv1)
    rwa [one_smul] at this
  have hR := (h_step_42898 L Ω F t ht X b S M hM).2 β
  have hreg : β.2.aux_decl_218 0 (M.red β.1 (φ / G β)) := ((hR.1 _).mp (hR.2.2.2 _ hO).1).2
  have aux_sym_8036 : M.red β.1 (φ / G β) ≠ 0 := by
    intro h0
    have := (hM.aux_sym_2057 β.1 _ hv1.le).mp h0
    rw [hv1] at this
    exact lt_irrefl _ this
  show 0 ≤ M.aux_sym_120 Ω β (φ / G β)
  rw [aux_sym_8119]
  rcases hreg with h | h
  · exact absurd h aux_sym_8036
  · exact h

end aux_sym_5167.AuxNs6225.AuxNs36
