import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section h_step_14025

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem aux_ne_zero_lem_171 (s : ι → F) (P : aux_sym_9762 Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = n}.Finite :=
  (Set.finite_range fun i => P.aux_sym_61 (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem aux_ne_zero_lem_446 {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) : ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = n}) ⟨_, i, hi, rfl⟩ (aux_ne_zero_lem_171 s P).bddBelow
  exact h

theorem aux_le_lem_8135 {s : ι → F} (P : aux_sym_9762 Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.aux_sym_61 (s i) :=
  csInf_le (aux_ne_zero_lem_171 s P).bddBelow ⟨i, hi, rfl⟩

theorem aux_lem_9642 (s : ι → F) (P : aux_sym_9762 Ω F) (i : ι) : P.aux_decl_218 (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (aux_le_lem_8135 P hi)

theorem aux_lem_10663 (hC : AuxNs2638) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : aux_sym_9762 Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : aux_sym_9762 Ω F | s i ≠ 0 ∧ P.aux_sym_61 (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.fld_2726 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := aux_ne_zero_lem_446 hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem aux_eq_lem_1949 (hC : AuxNs2638) {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) : aux_sym_6598 Ω s P = -low s P := by
  unfold aux_sym_6598
  rw [AuxNs6291.AuxNs84.aux_eq_lem_7444 _ (aux_lem_10663 hC hs)]

theorem ne_zero_of_valuation_nnreal_lem (hC : AuxNs2638) {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) :
    aux_decl_367 s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := aux_ne_zero_lem_446 hs P
  obtain ⟨-, -, h3⟩ := aux_ne_zero_lem_462 hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.aux_sym_350 ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.aux_sym_350 ^ low s P))) (Finset.mem_univ i))).ne'

theorem eq_of_nnreal_lem_126 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : aux_sym_6360 (x ⊔ y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (aux_sym_6850 hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (aux_sym_6850 hy h)]

theorem finset_ne_zero_lem_8 (hm : GaloisFinrankAlgHomStruct L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := AuxNs46.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg AuxNs46 (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact eq_of_nnreal_lem_126 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem finset_ne_zero_of_valuation_nnreal_lem_3 {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem aux_lem_19992 (k : AuxStruct41) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) :
    AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1)) := by
  obtain ⟨i, hi, e⟩ := aux_ne_zero_lem_446 hs P
  obtain ⟨-, -, h3⟩ := aux_ne_zero_lem_462 k.aux_sym_5632 P hi
  rw [e] at h3
  have h := finset_ne_zero_lem_8 (k.aux_sym_5298 ht) (fun i => P.val (s i / P.aux_sym_350 ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.aux_sym_350 ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg AuxNs46 (funext fun b => ?_)).mpr h
  exact congrArg aux_sym_6360 (finset_ne_zero_of_valuation_nnreal_lem_3 b.1 (fun i => P.val (s i / P.aux_sym_350 ^ low s P)))

theorem aux_le_lem_3618 (k : AuxStruct41) (ht : AuxNs311 L t) {s : ι → F} (hs : s ≠ 0) (P : aux_sym_9762 Ω F) :
    0 ≤ aux_decl_372 L s t P := by
  obtain ⟨i, hi, e⟩ := aux_ne_zero_lem_446 hs P
  obtain ⟨-, -, h3⟩ := aux_ne_zero_lem_462 k.aux_sym_5632 P hi
  rw [e] at h3
  have hm := k.aux_sym_5298 ht
  have hp := hm.product _ h3
  have hle := hm.fld_1035.mono hm.both (aux_lem_19992 k ht hs P) hp.1 fun b => aux_sym_6850
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.aux_sym_350 ^ low s P))) (Finset.mem_univ i))
  unfold aux_decl_372
  linarith [hp.2]

theorem aux_le_lem_1014 (k : AuxStruct41) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (aux_sym_6598 Ω s).aux_sym_377 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (aux_decl_448 Ω (s i) + aux_sym_6598 Ω s).aux_sym_377 := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (aux_decl_448 Ω (s i) + aux_sym_6598 Ω s) P
    rw [Finsupp.add_apply, AuxNs6291.aux_sym_171 k.aux_sym_5632.fld_2726 hi, aux_eq_lem_1949 k.aux_sym_5632 hs]
    linarith [aux_le_lem_8135 P hi]
  rw [AuxNs84.aux_lem_25787, k.aux_sym_5632.fld_2902 Ω F (s i) hi] at h
  linarith

theorem aux_mem_lem_1616 (k : AuxStruct41) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : aux_decl_730 Ω s l ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s) := by
  rw [k.aux_sym_5632.aux_sym_3971 Ω F (aux_sym_6598 Ω s) (aux_decl_730 Ω s l)]
  intro P
  rw [aux_eq_lem_1949 k.aux_sym_5632 hs, neg_neg]
  unfold aux_decl_730
  refine P.sum_mem_of_finset_lem_38 k.aux_sym_5632.aux_sym_3120 _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [aux_sym_2745, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [aux_sym_2745, P.alg_hom_eq_lem_51 k.aux_sym_5632.aux_sym_7194 k.aux_sym_5632.fld_124 hl (s i)]
      exact aux_le_lem_8135 P hi

theorem aux_eq_lem_3561 (k : AuxStruct41) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (aux_sym_1389 Ω s σ).aux_sym_377 = (aux_sym_6598 Ω s).aux_sym_377 := by
  rw [aux_sym_1389, AuxNs84.aux_lem_25787, k.aux_sym_5632.fld_2902 Ω F σ hσ, zero_add]

theorem aux_iff_lem_1610 (k : AuxStruct41) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s) ↔ 0 ≤ aux_sym_1389 Ω s σ := by
  rw [k.aux_sym_5632.aux_sym_3971 Ω F (aux_sym_6598 Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.aux_iff_lem_967 hσ]
  simp only [aux_sym_1389, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    AuxNs6291.aux_sym_171 k.aux_sym_5632.fld_2726 hσ, aux_eq_lem_1949 k.aux_sym_5632 hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem aux_eq_lem_7858 (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem aux_eq_lem_4096 (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem aux_eq_lem_11528 (h : Set.range s' = Set.range s) (P : aux_sym_9762 Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := aux_eq_lem_7858 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := aux_eq_lem_4096 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem finset_eq_lem_26 {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem aux_eq_lem_3984 (h : Set.range s' = Set.range s) : aux_sym_6598 Ω s' = aux_sym_6598 Ω s := by
  simp only [aux_sym_6598, aux_eq_lem_11528 h]

theorem eq_of_valuation_nnreal_lem_11 (h : Set.range s' = Set.range s) (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) :
    aux_decl_367 s' P b = aux_decl_367 s P b := by
  unfold aux_decl_367
  rw [aux_eq_lem_11528 h P]
  exact finset_eq_lem_26 h fun a => b (P.val (a / P.aux_sym_350 ^ low s P))

theorem eq_of_valuation_nnreal_lem_28 (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    aux_sym_2135 s' n b φ = aux_sym_2135 s n b φ := by
  unfold aux_sym_2135
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := aux_eq_lem_7858 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := aux_eq_lem_4096 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem of_finset_lem_67 (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : AuxNs295 Φ s) : AuxNs295 Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := aux_eq_lem_4096 h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := aux_eq_lem_7858 h a
  obtain ⟨c', hc'⟩ := aux_eq_lem_7858 h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem of_finset_lem_34 (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : aux_sym_8606 L t Φ s σ) :
    aux_sym_8606 L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [aux_eq_lem_3984 h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, aux_sym_6589⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [aux_sym_6589 i]
  congr 1
  exact (finset_eq_lem_26 h fun a => M.v i a).symm

end Range

end h_step_14025

theorem aux_sym_9695 : auxDef_14060 := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨aux_eq_lem_1949 k.aux_sym_5632 hs P, aux_lem_9642 s P, aux_ne_zero_lem_446 hs P,
    fun b => ne_zero_of_valuation_nnreal_lem k.aux_sym_5632 hs P b.1, aux_lem_19992 k ht hs P, aux_le_lem_3618 k ht hs P⟩,
    aux_le_lem_1014 k hs, aux_mem_lem_1616 k hs, fun σ hσ => ⟨aux_eq_lem_3561 k s hσ, aux_iff_lem_1610 k hs hσ⟩,
    fun κ _ s' h => ⟨aux_eq_lem_3984 h, funext fun P => by simp only [aux_decl_372, eq_of_valuation_nnreal_lem_11 h],
      fun n b => funext (eq_of_valuation_nnreal_lem_28 h n b), fun Φ => ⟨of_finset_lem_67 h, fun σ hσ => of_finset_lem_34 h hσ⟩⟩⟩

end aux_sym_5167.AuxNs6225.Inter
