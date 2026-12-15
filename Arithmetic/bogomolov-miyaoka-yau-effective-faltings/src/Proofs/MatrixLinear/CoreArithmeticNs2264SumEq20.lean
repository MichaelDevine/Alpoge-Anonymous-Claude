import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MatrixLinearNs330

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem sum_eq_lem_20 (hC : LinearRecurrenceNs64) (P : Place L K) {a b : K} (ha : a ≠ 0) (hb : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) b) :
    a + b ≠ 0 := by
  intro h
  have hb' : b = -a := eq_neg_of_add_eq_zero_right h
  rcases hb with polynomial_rings_eq_lem_496 | hb1
  · rw [polynomial_rings_eq_lem_496] at hb'
    exact ha (neg_eq_zero.1 hb'.symm)
  · rw [hb', P.artin_galois_eq_lem_102 hC.val_eq_lem_308] at hb1
    omega

theorem mvpoly_poly_val_le_lem (hC : LinearRecurrenceNs64) (P : Place L K) {ι : Type} (v : ι → K) (core_arithmetic_eq_lem_15176 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i => P.nat_deg_exists_lem (v i)) : LinearIndependent L v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  have coeff_ne_zero_of_val_lem : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, artin_galois_exists_of_submodule_matrix_lem⟩ := (s.filter fun j => g j ≠ 0).exists_min_image (fun j => P.nat_deg_exists_lem (v j)) coeff_ne_zero_of_val_lem
  have h1 : ∑ j ∈ s.filter (fun j => g j ≠ 0), g j • v j = ∑ j ∈ s, g j • v j :=
    Finset.sum_filter_of_ne fun x _ hx h0 => hx (by rw [h0, zero_smul])
  have hmem := Finset.mem_filter.1 matrix_linear_eq_zero_lem_1390
  have ha : g i0 • v i0 ≠ 0 := smul_ne_zero hmem.2 (core_arithmetic_eq_lem_15176 i0)
  have h_abs_le_hyp_136 : P.nat_deg_exists_lem (g i0 • v i0) = P.nat_deg_exists_lem (v i0) := by
    rw [Algebra.smul_def]
    exact P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 hmem.2 _
  have h_prod_mem_hyp_4 : P.suppSumProdDef (P.nat_deg_exists_lem (g i0 • v i0) + 1) (∑ j ∈ (s.filter fun j => g j ≠ 0).erase i0, g j • v j) := by
    apply P.sum_mem_lem_1008 hC.artinGaloisDef_482
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    have h_ne_zero_hyp_298 := (Finset.mem_filter.1 hjs).2
    right
    rw [h_abs_le_hyp_136, Algebra.smul_def, P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 h_ne_zero_hyp_298]
    have h2 := artin_galois_exists_of_submodule_matrix_lem j hjs
    have h3 : P.nat_deg_exists_lem (v j) ≠ P.nat_deg_exists_lem (v i0) := fun h => hji (hinj h)
    omega
  exact sum_eq_lem_20 hC P ha h_prod_mem_hyp_4 ((Finset.add_sum_erase _ (fun j => g j • v j) matrix_linear_eq_zero_lem_1390).trans (h1.trans hg))

theorem coreArithmeticDef_992 (hC : LinearRecurrenceNs64) (P : Place L K) (W : Submodule L K) [Module.Finite L W] :
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.nat_deg_exists_lem q = j := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set ℤ, S = {j | ∃ q ∈ W, q ≠ 0 ∧ P.nat_deg_exists_lem q = j} := ⟨_, rfl⟩
  have h_le_hyp_5492 : ∀ j, j ∈ S ↔ ∃ q ∈ W, q ≠ 0 ∧ P.nat_deg_exists_lem q = j := by intro j; rw [hS]; rfl
  have h_mem_hyp_3572 : ∀ j ∈ S, ∃ q, q ∈ W ∧ q ≠ 0 ∧ P.nat_deg_exists_lem q = j := fun j hj => by
    obtain ⟨q, hq, h0, ho⟩ := (h_le_hyp_5492 j).1 hj
    exact ⟨q, hq, h0, ho⟩
  choose! pick hpW hp0 hpo using h_mem_hyp_3572
  have hli : ∀ T : Finset ℤ, (↑T ⊆ S) → T.card ≤ finrank L W := by
    intro T hT
    have hind : LinearIndependent L (fun j : T => (⟨pick j, hpW j (hT j.2)⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      apply mvpoly_poly_val_le_lem hC P
      · intro j
        exact hp0 j (hT j.2)
      · intro a b h
        change P.nat_deg_exists_lem (pick a) = P.nat_deg_exists_lem (pick b) at h
        rw [hpo a (hT a.2), hpo b (hT b.2)] at h
        exact Subtype.ext h
    have := hind.fintype_card_le_finrank
    simpa using this
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hT, h_mem_hyp_1064⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank L W + 1)
    have := hli T hT
    omega
  have h_le_hyp_3340 : ∀ j, j ∈ hfin.toFinset ↔ j ∈ S := fun j => hfin.mem_toFinset
  have h_mem_hyp_2074 : ∀ n : ℕ, ∀ w ∈ W, (hfin.toFinset.filter (fun j => P.nat_deg_exists_lem w ≤ j)).card ≤ n →
      w ∈ Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    intro n
    induction n with
    | zero =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      · exfalso
        have hm : P.nat_deg_exists_lem w ∈ hfin.toFinset.filter (fun j => P.nat_deg_exists_lem w ≤ j) :=
          Finset.mem_filter.2 ⟨(h_le_hyp_3340 _).2 ((h_le_hyp_5492 _).2 ⟨w, hw, hw0, rfl⟩), le_refl _⟩
        have := Finset.card_pos.2 ⟨_, hm⟩
        omega
    | succ n ih =>
      intro w hw hc
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      have h_mem_hyp_3684 : P.nat_deg_exists_lem w ∈ S := (h_le_hyp_5492 _).2 ⟨w, hw, hw0, rfl⟩
      have hb := hpW _ h_mem_hyp_3684
      have polynomial_rings_eq_lem_496 := hp0 _ h_mem_hyp_3684
      have hbo := hpo _ h_mem_hyp_3684
      have hmem : P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w) ∈
          Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) :=
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
          (Finset.mem_image_of_mem pick ((h_le_hyp_3340 _).2 h_mem_hyp_3684))))
      have hw' : w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w) ∈ W := W.sub_mem hw (W.smul_mem _ hb)
      have polynomial_rings_eq_lem_1442 : P.nat_deg_exists_lem (w / pick (P.nat_deg_exists_lem w)) = 0 := by
        rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hw0 polynomial_rings_eq_lem_496, hbo, sub_self]
      have hx := P.matrix_linear_prop_lem_254 hC.val_fld_4816 (Or.inr polynomial_rings_eq_lem_1442.ge : P.suppSumProdDef 0 (w / pick (P.nat_deg_exists_lem w)))
      have coreArithmeticDef_2274 : w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w) =
          pick (P.nat_deg_exists_lem w) * (w / pick (P.nat_deg_exists_lem w) - algebraMap L K (P.val (w / pick (P.nat_deg_exists_lem w)))) := by
        rw [Algebra.smul_def]
        field_simp
        try ring
      have IsSumExistsPred28 : P.suppSumProdDef (P.nat_deg_exists_lem w + 1) (w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w)) := by
        rw [coreArithmeticDef_2274]
        exact P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (Or.inr (le_of_eq hbo.symm)) hx
      by_cases h0 : w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w) = 0
      · rw [sub_eq_zero.1 h0]; exact hmem
      have hlt : P.nat_deg_exists_lem w < P.nat_deg_exists_lem (w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w)) := by
        rcases IsSumExistsPred28 with h | h
        · exact absurd h h0
        · omega
      have hsub : hfin.toFinset.filter (fun i => P.nat_deg_exists_lem (w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w)) ≤ i)
          ⊂ hfin.toFinset.filter (fun i => P.nat_deg_exists_lem w ≤ i) := by
        refine (Finset.ssubset_iff_of_subset ?_).2 ⟨P.nat_deg_exists_lem w, ?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        · exact Finset.mem_filter.2 ⟨(h_le_hyp_3340 _).2 h_mem_hyp_3684, le_refl _⟩
        · rw [Finset.mem_filter]
          omega
      have hcard := Finset.card_lt_card hsub
      have h2 := ih _ hw' (by omega)
      have h3 : w = (w - P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w)) +
          P.val (w / pick (P.nat_deg_exists_lem w)) • pick (P.nat_deg_exists_lem w) := by abel
      rw [h3]
      exact Submodule.add_mem _ h2 hmem
  have heq : W = Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K) := by
    apply le_antisymm
    · intro w hw
      exact h_mem_hyp_2074 _ w hw le_rfl
    · rw [Submodule.span_le]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hpW j ((h_le_hyp_3340 j).1 hj)
  refine ⟨hfin.toFinset, le_antisymm (hli _ (by simp)) ?_, fun j => by rw [h_le_hyp_3340, h_le_hyp_5492]⟩
  calc finrank L W = finrank L (Submodule.span L ((hfin.toFinset.image pick : Finset K) : Set K)) := by
        rw [← heq]
    _ ≤ (hfin.toFinset.image pick).card := finrank_span_finset_le_card _
    _ ≤ hfin.toFinset.card := Finset.card_image_le

end MatrixLinearNs330

theorem matrix_linear_eq_lem_8624 : IsMatrixLinearEqPred1442 := by
  intro hC L K _ _ _ _ P
  exact ⟨fun ι v core_arithmetic_eq_lem_15176 hinj => MatrixLinearNs330.mvpoly_poly_val_le_lem hC P v core_arithmetic_eq_lem_15176 hinj, fun W _ => MatrixLinearNs330.coreArithmeticDef_992 hC P W⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
