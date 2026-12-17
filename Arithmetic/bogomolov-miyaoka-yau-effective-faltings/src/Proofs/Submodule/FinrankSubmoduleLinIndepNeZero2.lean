import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FinrankSubmoduleNs

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem aux_sym_110 (hC : AuxNs2638) (P : aux_sym_9762 L K) {a b : K} (ha : a ≠ 0) (hb : P.aux_decl_218 (P.aux_sym_61 a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with aux_sym_989 | hb1
  · rw [aux_sym_989] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.aux_sym_285 hC.aux_sym_7194] at hb1
    omega

theorem aux_lem_150 (hC : AuxNs2638) (P : aux_sym_9762 L K) {ι : Type} (v : ι → K) (aux_sym_6589 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.aux_sym_61 (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have aux_sym_8036 : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, aux_sym_8999, aux_sym_2099⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.aux_sym_61 (v j)) aux_sym_8036
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 aux_sym_8999
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (aux_sym_6589 i0)
  have h_step_25904 : P.aux_sym_61 (g i0 • v i0) = P.aux_sym_61 (v i0) := by
    rw [Algebra.smul_def]
    exact P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 hmem.2 _
  have h_step_12352 : P.aux_decl_218 (P.aux_sym_61 (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.sum_mem_of_finset_lem_38 hC.aux_sym_3120
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have h_step_9107 := (Finset.mem_filter.1 hjs).2
    right
    rw [h_step_25904, Algebra.smul_def, P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 h_step_9107]
    have h2 := aux_sym_2099 j hjs
    have h3 : P.aux_sym_61 (v j) ≠ P.aux_sym_61 (v i0) := fun h => hji (hinj h)
    omega
  exact aux_sym_110 hC P ha h_step_12352 ((Finset.add_sum_erase _ (fun j => g j • v j) aux_sym_8999).trans (h1.trans hg))

theorem aux_sym_3699 (hC : AuxNs2638) (P : aux_sym_9762 L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.aux_sym_61 q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.aux_sym_61 q = j} := ⟨_, rfl⟩
  have h_step_19773 : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.aux_sym_61 q = j := by intro j; rw [hS]; rfl
  have h_step_46044 : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.aux_sym_61 q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (h_step_19773 j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using h_step_46044
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply aux_lem_150 hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.aux_sym_61 (pick a) = P.aux_sym_61 (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, h_step_13241⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have h_step_12186 : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have h_step_26873 : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.aux_sym_61 w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.aux_sym_61 w ∈ hfin.toFinset.filter (fun j => P.aux_sym_61 w ≤ j) :=
          Finset.mem_filter.2 ⟨(h_step_12186 _).2 ((h_step_19773 _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have h_step_47315 : P.aux_sym_61 w ∈ S := (h_step_19773 _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ h_step_47315
      have aux_sym_989 := hp0 _ h_step_47315
      have hbo := hpo _ h_step_47315
      have hmem : P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((h_step_12186 _).2 h_step_47315))))
      have hw' : w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have aux_sym_2439 : P.aux_sym_61 (w / pick (P.aux_sym_61 w)) = 0 := by
        rw [P.aux_eq_lem_10546 hC.aux_sym_7194 hw0 aux_sym_989, hbo, sub_self]
      have hx := P.aux_sym_1310 hC.aux_sym_7926 (Or.inr aux_sym_2439.ge : P.aux_decl_218 0 (w / pick (P.aux_sym_61 w)))
      have aux_sym_8526 : w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w) =
          pick (P.aux_sym_61 w) * (w / pick (P.aux_sym_61 w) - algebraMap L K (P.val (w / pick (P.aux_sym_61 w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have aux_sym_1561 : P.aux_decl_218 (P.aux_sym_61 w + 1) (w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w)) := by
        rw [aux_sym_8526]
        exact P.aux_sym_1014 hC.aux_sym_7194 (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.aux_sym_61 w < P.aux_sym_61 (w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w)) := by
        rcases aux_sym_1561 with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.aux_sym_61 (w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.aux_sym_61 w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.aux_sym_61 w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(h_step_12186 _).2 h_step_47315, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w)) +
          P.val (w / pick (P.aux_sym_61 w)) • pick (P.aux_sym_61 w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact h_step_26873 _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((h_step_12186 j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [h_step_12186, h_step_19773]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end FinrankSubmoduleNs

theorem aux_lem_20282 : auxDef_10375 := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v aux_sym_6589 hinj => FinrankSubmoduleNs.aux_lem_150 hC P v aux_sym_6589 hinj, fun W _ => FinrankSubmoduleNs.aux_sym_3699 hC P W⟩

end aux_sym_5167.AuxNs6291.AuxNs3879
