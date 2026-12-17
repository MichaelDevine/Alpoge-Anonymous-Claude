import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs2609

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (hC : AuxNs2638)
include hC

theorem aux_eq_lem_3458 {E : AuxNs84 Ω F} {a : F} (ha0 : a ≠ 0) (P : aux_sym_9762 Ω F) :
    P.aux_sym_61 (a * P.aux_sym_350 ^ E P) = P.aux_sym_61 a + E P := by
  rw [hC.aux_sym_7194 Ω F P _ _ ha0 (zpow_ne_zero _ (P.aux_ne_zero_lem_266 hC.fld_1474)),
    P.aux_eq_lem_11419 hC.aux_sym_7194 (P.aux_ne_zero_lem_266 hC.fld_1474), P.aux_eq_lem_12895 hC.fld_1474, mul_one]

theorem aux_sym_189 {E : AuxNs84 Ω F} {a : F} (ha : a ∈ aux_sym_2217 Ω E) (ha0 : a ≠ 0) (P : aux_sym_9762 Ω F) :
    0 ≤ P.aux_sym_61 a + E P := by
  have h := aux_lem_6926 hC ha P
  rwa [P.aux_iff_lem_967 (mul_ne_zero ha0 (zpow_ne_zero _ (P.aux_ne_zero_lem_266 hC.fld_1474))),
    aux_eq_lem_3458 hC ha0] at h

theorem aux_lem_580 {E : AuxNs84 Ω F} {a : F} (ha : a ∈ aux_sym_2217 Ω E) (ha0 : a ≠ 0) (P : aux_sym_9762 Ω F) :
    P.val (a * P.aux_sym_350 ^ E P) = 0 ↔ P.aux_sym_61 a + E P ≠ 0 := by
  have hy : a * P.aux_sym_350 ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.aux_ne_zero_lem_266 hC.fld_1474))
  have h0 := aux_sym_189 hC ha ha0 P
  constructor
  · intro h
    have h1 := P.aux_sym_1310 hC.aux_sym_7926 (aux_lem_6926 hC ha P)
    rw [h, map_zero, sub_zero, P.aux_iff_lem_967 hy, aux_eq_lem_3458 hC ha0] at h1
    omega
  · intro h
    apply P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
    rw [map_zero, sub_zero, P.aux_iff_lem_967 hy, aux_eq_lem_3458 hC ha0]
    omega

theorem aux_sym_290 (P : aux_sym_9762 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (0 : Ω)

theorem sum_lem_4 {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : aux_sym_9762 Ω F)
    (hf : ∀ i ∈ s, P.aux_decl_218 0 (f i)) :
    P.aux_decl_218 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.aux_sym_10205 0, by simpa using aux_sym_290 hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, aux_sym_6589⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h_step_17731 := hf j (Finset.mem_insert_self j s)
    have hm : P.aux_decl_218 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_1816 hC.fld_124 (c j)) h_step_17731
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.aux_sym_3120 Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hm hg, aux_sym_6589,
      P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 (c j)) h_step_17731,
      P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]

theorem aux_iff_lem_33 {E : AuxNs84 Ω F} {a : F} (ha : a ∈ aux_sym_2217 Ω E) (ha0 : a ≠ 0) (P : aux_sym_9762 Ω F) :
    P ∈ (aux_decl_448 Ω a + E).support ↔ P.val (a * P.aux_sym_350 ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, aux_sym_171 hC.fld_2726 ha0,
    aux_lem_580 hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]

variable (Ω) in
def aux_sym_113 (S : Finset F) (l : S → L) : F := ∑ i : S, aux_sym_2745 Ω (l i) * (i : F)

def aux_sym_317 (S : Finset F) (P : aux_sym_9762 Ω F) (i : S) : Ω := P.val ((i : F) * P.aux_sym_350 ^ aux_sym_3308 Ω S P)

omit [AuxNs699 Ω F] in
theorem aux_mem_lem_47 {S : Finset F} (hS : ∀ s ∈ S, s ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S)) (l : S → L) :
    aux_sym_113 Ω S l ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem aux_lem_6052 (hC : AuxNs2638) {S : Finset F} (hS : ∀ s ∈ S, s ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S)) (l : S → L)
    (P : aux_sym_9762 Ω F) :
    P.val (aux_sym_113 Ω S l * P.aux_sym_350 ^ aux_sym_3308 Ω S P) = ∑ i, algebraMap L Ω (l i) * aux_sym_317 S P i := by
  simp only [aux_sym_113, Finset.sum_mul, mul_assoc]
  exact (sum_lem_4 hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.aux_sym_350 ^ aux_sym_3308 Ω S P) P fun i _ => aux_lem_6926 hC (hS i i.2) P).2

omit [AuxNs699 Ω F] in
theorem aux_eq_lem_3253 {S : Finset F} (P : aux_sym_9762 Ω F) (h : aux_sym_3308 Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    aux_decl_367 (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (aux_sym_317 S P i) := by
  simp only [aux_decl_367, aux_sym_317, h, zpow_neg, div_eq_mul_inv]

end

end AuxNs2609

theorem AuxNs2609 : auxDef_12546 := by
  intro hB hAv h_step_36575 L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS aux_sym_8921 Q hQ
  have hC := hB.1
  obtain ⟨h_step_8232, -, h_step_8996⟩ := h_step_36575 Ω F
  obtain ⟨hmem, -, h_step_37899⟩ := h_step_8232 S hS
  obtain ⟨hA1, hA2, aux_sym_5044⟩ := hAv L Ω t hL S
  have := hL.fld_2584
  have aux_sym_7047 : ∀ P : aux_sym_9762 Ω F, AuxNs2609.aux_sym_317 S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, h_step_26621⟩ := h_step_37899 P
    exact (AuxNs2609.aux_lem_580 hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, h_step_18726, h_step_19906⟩ := hA2 F (fun i : S => (i : F)) hS.aux_sym_82
  obtain ⟨aux_sym_7933, h_step_17229⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => h_step_18726 h.symm, hQ⟩)
  have hs0 : AuxNs2609.aux_sym_113 Ω S aux_sym_7933 ≠ 0 := by
    have := h_step_19906 aux_sym_7933 (h_step_17229 z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have h_step_31721 := AuxNs2609.aux_mem_lem_47 hmem aux_sym_7933
  have h_step_1054 := AuxNs2609.aux_iff_lem_33 hC h_step_31721 hs0
  obtain ⟨aux_sym_3199, hP2⟩ : (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S aux_sym_7933) + aux_sym_3308 Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg AuxNs84.aux_sym_377 h
    have h0 : AuxNs84.aux_sym_377 (0 : AuxNs84 Ω F) = 0 := by simp [AuxNs84.aux_sym_377]
    rw [AuxNs84.aux_lem_25787, hC.fld_2902 Ω F _ hs0, h0] at h1
    omega
  have := hC.fld_2430 Ω F
  obtain ⟨aux_sym_918, hP1⟩ := Infinite.exists_notMem_finset (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S aux_sym_7933) + aux_sym_3308 Ω S).support
  have h_step_29919 : ∑ i, algebraMap L Ω (aux_sym_7933 i) * AuxNs2609.aux_sym_317 S aux_sym_918 i ≠ 0 := by
    rw [← AuxNs2609.aux_lem_6052 hC hmem aux_sym_7933 aux_sym_918]
    exact fun h => hP1 ((h_step_1054 aux_sym_918).mpr h)
  obtain ⟨-, aux_sym_4884, h_step_33051, h_step_8187⟩ := aux_sym_5044 (AuxNs2609.aux_sym_317 S aux_sym_918) aux_sym_7933 h_step_29919
  have hz : ∀ P : aux_sym_9762 Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • AuxNs2609.aux_sym_317 S P i ≠ 0 := fun P => hA2 Ω (AuxNs2609.aux_sym_317 S P) (aux_sym_7047 P)
  choose aux_sym_8275 h_step_42969 hzf using hz
  obtain ⟨l1, aux_sym_2961⟩ := hA1 (aux_sym_4884 ∪ (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S aux_sym_7933) + aux_sym_3308 Ω S).support.image aux_sym_8275) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨h_step_33051, fun ⟨P, _, h⟩ => h_step_42969 P h⟩)
  have hV1 : ∀ P ∈ (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S aux_sym_7933) + aux_sym_3308 Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * AuxNs2609.aux_sym_317 S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (aux_sym_2961 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem aux_sym_8275 hP)))
    simpa only [smul_eq_mul] using this
  have h_step_29641 := hV1 aux_sym_3199 hP2
  have hp2 := (aux_sym_5044 (AuxNs2609.aux_sym_317 S aux_sym_3199) l1 h_step_29641).1
  have aux_sym_9197 := h_step_8187 l1 (fun z hz => aux_sym_2961 z (Finset.mem_union_left _ hz)) _ hp2
  have h_step_984 := AuxNs2609.aux_mem_lem_47 hmem l1
  have hs1 : AuxNs2609.aux_sym_113 Ω S l1 ≠ 0 := fun h => h_step_29641 (by
    rw [← AuxNs2609.aux_lem_6052 hC hmem l1 aux_sym_3199, h, zero_mul, AuxNs2609.aux_sym_290 hC])
  have h_step_13865 : AuxNs2755 Ω [-AuxNs2609.aux_sym_113 Ω S aux_sym_7933 / AuxNs2609.aux_sym_113 Ω S l1] := by
    intro v aux_sym_6589 e he
    rw [List.mem_singleton] at aux_sym_6589
    subst aux_sym_6589
    have h1 : AuxNs2609.aux_sym_113 Ω S aux_sym_7933 = algebraMap Ω F (-e) * AuxNs2609.aux_sym_113 Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (h_step_1054 aux_sym_3199).mp hP2
    rw [h1, mul_assoc, aux_sym_3199.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      (aux_sym_3199.aux_sym_1816 hC.fld_124 _) (aux_lem_6926 hC h_step_984 aux_sym_3199),
      aux_sym_3199.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, AuxNs2609.aux_lem_6052 hC hmem l1 aux_sym_3199] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact h_step_29641 h3
  have h_step_36781 := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (h_step_8996 _ h_step_13865).1
  have hfin := ((aux_sym_9197.union h_step_36781).union
    (Q.image fun z => -(aux_sym_7933 ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨h_step_42556, h_step_33696⟩, h_step_36346⟩, hc0⟩ := hc
  have hsplit : ∀ P : aux_sym_9762 Ω F,
      P.val (AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i) * P.aux_sym_350 ^ aux_sym_3308 Ω S P) =
        P.val (AuxNs2609.aux_sym_113 Ω S aux_sym_7933 * P.aux_sym_350 ^ aux_sym_3308 Ω S P) +
          algebraMap L Ω c * P.val (AuxNs2609.aux_sym_113 Ω S l1 * P.aux_sym_350 ^ aux_sym_3308 Ω S P) := by
    intro P
    simp only [AuxNs2609.aux_lem_6052 hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i) =
      AuxNs2609.aux_sym_113 Ω S aux_sym_7933 + algebraMap Ω F (algebraMap L Ω c) * AuxNs2609.aux_sym_113 Ω S l1 := by
    simp only [AuxNs2609.aux_sym_113, aux_sym_2745, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit aux_sym_3199
    rw [h, zero_mul, AuxNs2609.aux_sym_290 hC, (h_step_1054 aux_sym_3199).mp hP2, zero_add,
      AuxNs2609.aux_lem_6052 hC hmem l1 aux_sym_3199] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) h_step_29641 h1.symm
  have ham := AuxNs2609.aux_mem_lem_47 hmem (fun i => aux_sym_7933 i + c * l1 i)
  refine ⟨fun i => aux_sym_7933 i + c * l1 i, AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i),
    (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i)) + aux_sym_3308 Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have h_step_16954 : (fun i => aux_sym_7933 i + c * l1 i) ⬝ᵥ z = aux_sym_7933 ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [h_step_16954] at h
    have h0 := h_step_17229 z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply h_step_36346
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have aux_sym_8282 : (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i)) + aux_sym_3308 Ω S) P =
        P.aux_sym_61 (AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i)) + aux_sym_3308 Ω S P := by
      rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 ha0]
    have hn := AuxNs2609.aux_sym_189 hC ham ha0 P
    have hle : P.aux_sym_61 (AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i)) + aux_sym_3308 Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (AuxNs2609.aux_sym_113 Ω S l1 * P.aux_sym_350 ^ aux_sym_3308 Ω S P) = 0
      · have hP : P ∉ (aux_decl_448 Ω (AuxNs2609.aux_sym_113 Ω S aux_sym_7933) + aux_sym_3308 Ω S).support := fun hP =>
          hV1 P hP (by rw [← AuxNs2609.aux_lem_6052 hC hmem l1 P]; exact h1)
        have h0 : P.val (AuxNs2609.aux_sym_113 Ω S aux_sym_7933 * P.aux_sym_350 ^ aux_sym_3308 Ω S P) ≠ 0 := fun h =>
          hP ((h_step_1054 P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (AuxNs2609.aux_lem_580 hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have h_step_47330 : P.aux_sym_61 (AuxNs2609.aux_sym_113 Ω S l1) + aux_sym_3308 Ω S P = 0 := by
          by_contra h
          exact h1 ((AuxNs2609.aux_lem_580 hC h_step_984 hs1 P).mpr h)
        have hdc : AuxNs2609.aux_sym_113 Ω S l1 * (AuxNs2609.aux_sym_113 Ω S aux_sym_7933 / AuxNs2609.aux_sym_113 Ω S l1) =
            AuxNs2609.aux_sym_113 Ω S aux_sym_7933 := mul_div_cancel₀ _ hs1
        have hu : AuxNs2609.aux_sym_113 Ω S (fun i => aux_sym_7933 i + c * l1 i) = -AuxNs2609.aux_sym_113 Ω S l1 *
            (-AuxNs2609.aux_sym_113 Ω S aux_sym_7933 / AuxNs2609.aux_sym_113 Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have aux_sym_8036 : -AuxNs2609.aux_sym_113 Ω S aux_sym_7933 / AuxNs2609.aux_sym_113 Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.aux_sym_7194 Ω F P _ _ (neg_ne_zero.mpr hs1) aux_sym_8036
        rw [← hu, P.aux_sym_285 hC.aux_sym_7194] at h4
        apply h_step_33696
        show ∃ P : aux_sym_9762 Ω F, 2 ≤ P.aux_sym_61 (-AuxNs2609.aux_sym_113 Ω S aux_sym_7933 / AuxNs2609.aux_sym_113 Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [aux_sym_8282]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * AuxNs2609.aux_sym_317 S aux_sym_3199 i) =
        Finset.univ.sup fun i => b.1 (AuxNs2609.aux_sym_317 S aux_sym_3199 i)
    · refine ⟨aux_sym_3199, ?_⟩
      rw [hsplit, (h_step_1054 aux_sym_3199).mp hP2, zero_add, AuxNs2609.aux_lem_6052 hC hmem l1 aux_sym_3199, map_mul, b.2.1 c hc0,
        one_mul, hb, AuxNs2609.aux_eq_lem_3253 aux_sym_3199 (h_step_37899 aux_sym_3199).1]
    · refine ⟨aux_sym_918, ?_⟩
      rw [AuxNs2609.aux_lem_6052 hC hmem _ aux_sym_918, AuxNs2609.aux_eq_lem_3253 aux_sym_918 (h_step_37899 aux_sym_918).1]
      by_contra h
      exact h_step_42556 ⟨b, hb, h⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
