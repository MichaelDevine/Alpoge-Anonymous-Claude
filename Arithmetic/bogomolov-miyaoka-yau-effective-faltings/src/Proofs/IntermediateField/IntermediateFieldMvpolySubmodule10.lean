module
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial AuxNs2626

theorem aux_lem_31277 : auxDef_8127 := by
  intro G G' hGG' h_step_32240 h_step_50180 h_step_29959 h_step_2826 hSA h_step_20468 E g γ ι _ _ c z x hc hz hx h_step_26873
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, h_step_9118, h_step_1327, h_step_29274, h_step_24572, h_step_41546⟩ := aux_subset_lem_151 E.y c
  have h_step_25858 : Y₂.Finite := (Set.finite_range E.y).subset h_step_9118
  have h_step_35004 : J.Finite := ((Set.finite_range c).union h_step_25858).subset h_step_1327
  let : Fintype Y₂ := h_step_25858.fintype
  let : Fintype J := h_step_35004.fintype
  let E' : AuxNs1828 := { K := E.K, τ := J, y := Subtype.val, indep := h_step_24572 }
  have hsq := aux_le_lem_9836 hG g
  have aux_sym_4939 := aux_sym_5016 hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have aux_sym_7803 := aux_sym_5016 hG (G g)
  have h_step_31035 : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_step_9118 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_step_27550 : Fintype.card J ≤ 2 * g := by
    have h_step_53942 : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases h_step_1327 (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, aux_sym_9536 (G g) E.y (E.y i) := (h_step_32240 E g x x hx hx).2.2.2.2.1
  have h_step_27822 : ∀ a : J, aux_sym_9536 (G g) E.y (a : E.K) := fun a => by
    rcases h_step_1327 a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact aux_sym_10705 aux_sym_4939 (hc.2.2 i)
    · obtain ⟨i, hi⟩ := h_step_9118 h
      rw [← hi]
      exact hyi i
  have aux_sym_3171 : ∀ v, aux_sym_9536 (G g) E.y v → aux_sym_9536 (G (G g)) E'.y v := fun v aux_sym_6589 =>
    h_step_29959 E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans aux_sym_4939, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [aux_sym_6589, h_step_27822 _]⟩
      (option_lem_9 (by
        rw [Subtype.range_coe]
        exact h_step_41546 v (aux_sym_6781 E.indep aux_sym_6589)))
  have h_step_41736 : ∀ v, aux_sym_9536 g E.y v → aux_sym_9536 (G (G g)) E'.y v := fun v aux_sym_6589 =>
    aux_sym_3171 v (aux_sym_10705 aux_sym_4939 aux_sym_6589)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have h_step_35565 : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have h_step_51169 : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have h_step_40867 : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases h_step_1327 i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact h_step_35565 (Sum.inr j)
    · exact h_step_35565 (Sum.inl ⟨_, h⟩)
  obtain ⟨B, h_step_37778, h_step_8328, h_step_12421⟩ := exists_linearIndependent (gen w) (Set.range z)
  have h_step_19817 : B.Finite := (Set.finite_range z).subset h_step_37778
  let : Fintype B := h_step_19817.fintype
  have h_step_17621 : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := h_step_37778 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have h_step_53410 : ∀ b : B, aux_sym_9536 g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := h_step_37778 b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have h_step_8084 : ∀ k, aux_sym_9536 g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have h_step_48408 : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, h_step_8328]
    cases k
    · exact submodule_mem_lem_27 h_step_51169 h_step_26873
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ h_step_19320 using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) h_step_40867
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => h_step_41736 _ (h_step_53410 b)⟩
    (h_step_41736 _ (h_step_8084 k)) (h_step_48408 k)
  have aux_sym_7114 := aux_sym_5016 hG (G (G g))
  have h_step_40115 : ∀ l, aux_sym_9536 (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := h_step_9118 a.2
      have ha : aux_sym_9536 (G g) E.y (a : E.K) := hi ▸ hyi i
      exact aux_sym_10705 aux_sym_7114 (aux_sym_3171 _ ha)
    | inr i => exact aux_sym_10705 aux_sym_7114 (h_step_41736 _ (hc.2.2 i))
  choose P Q hP hQ h_step_17208 hPQ using fun k b => h_step_20468 E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      h_step_40115⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := aux_sym_4939.trans (aux_sym_7803.trans (aux_sym_7114.trans (aux_sym_5016 hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, aux_sym_388 (G e) (R k b) := fun k b => by
    refine aux_sym_6714 ?_ (aux_lem_8754 (hP k b) (prod_of_mvpoly_lem_2 _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := aux_le_lem_9836 hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => h_step_17208 k b
  have h_step_50466 : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (h_step_19320 (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := h_step_19320 none
    rw [h_step_50466]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp h_step_12421 (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have aux_sym_8159 : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp h_step_26873
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have h_step_23409 := he.trans (aux_sym_5016 hG e)
  obtain ⟨a', h_step_24691, h_step_25916⟩ := aeval_sum_mem_of_mvpoly_lem hG h_step_50180 h_step_2826 E c hc.2.2 h_step_23409
    (hz.2.1.trans h_step_23409) (Subtype.val : Y₂ → E.K) h_step_29274 R hR (fun j => a j) (fun j => (a j).2)
    ((aux_sym_8159 _ fun j => h_step_51169 (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(h_step_24691 j).1, aux_sym_10705 ?_ (h_step_24691 j).2⟩,
    (aux_sym_8159 a' fun j => h_step_51169 (h_step_24691 j).1).mpr h_step_25916⟩
  exact (aux_le_lem_4163 hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end aux_sym_5167.V.aux_sym_7037.AuxNs32
