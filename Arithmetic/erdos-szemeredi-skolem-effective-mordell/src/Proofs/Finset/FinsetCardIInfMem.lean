module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem aux_mem_lem_1269 {k : ℕ} {ι : Type} [Finite ι] (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : auxDef_8822 {x | ∃ l, x - c l ∈ H l} := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, H ∘ e.symm, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨e.symm l, hl⟩

private theorem aux_lem_29323 {k : ℕ} : auxDef_8822 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem aux_mem_lem_1155 {k : ℕ} (c : Fin k → ℤ) (H : AddSubgroup (Fin k → ℤ)) :
    auxDef_8822 {x | x - c ∈ H} :=
  ⟨1, fun _ => c, fun _ => H, by ext x; simp⟩

private theorem i_union_lem {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, auxDef_8822 (E i)) : auxDef_8822 (⋃ i, E i) := by
  choose m c H h_step_12015 using hE
  have hU : ⋃ i, E i = {x | ∃ p : (Σ i, Fin (m i)), x - c p.1 p.2 ∈ H p.1 p.2} := by
    ext x
    simp only [Set.mem_iUnion, h_step_12015, Set.mem_ofPred_eq, Sigma.exists]
  rw [hU]
  exact aux_mem_lem_1269 (fun p : (Σ i, Fin (m i)) => c p.1 p.2)
    (fun p : (Σ i, Fin (m i)) => H p.1 p.2)

private theorem aux_mem_lem_1337 {k : ℕ} {ι : Type} (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : auxDef_8822 {x | ∀ i, x - c i ∈ H i} := by
  by_cases h : ∃ x₀, ∀ i, x₀ - c i ∈ H i
  · obtain ⟨x₀, hx₀⟩ := h
    have hC : {x | ∀ i, x - c i ∈ H i} = {x | x - x₀ ∈ ⨅ i, H i} := by
      ext x
      simp only [Set.mem_ofPred_eq, AddSubgroup.mem_iInf]
      refine forall_congr' fun i => ?_
      have hx : x - c i = (x - x₀) + (x₀ - c i) := by abel
      rw [hx]
      exact add_mem_cancel_right (hx₀ i)
    rw [hC]
    exact aux_mem_lem_1155 x₀ _
  · have hC : {x | ∀ i, x - c i ∈ H i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [hC]
    exact aux_lem_29323

private theorem i_inter_lem_2 {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, auxDef_8822 (E i)) : auxDef_8822 (⋂ i, E i) := by
  choose m c H h_step_12015 using hE
  have hI : ⋂ i, E i = ⋃ f : (∀ i, Fin (m i)), {x | ∀ i, x - c i (f i) ∈ H i (f i)} := by
    ext x
    simp only [Set.mem_iInter, h_step_12015, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hI]
  exact i_union_lem _ fun f => aux_mem_lem_1337 _ _

private def finsetProdDef_6 {G : Type} [CommGroup G] {k m : ℕ} (γ : Fin m → Fin k → G) :
    AddSubgroup (Fin k → ℤ) where
  carrier := {n | ∀ l, ∏ i, γ l i ^ n i = 1}
  zero_mem' := by
    intro l
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro l
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha l, hb l, mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, ha l, inv_one]

private theorem prod_iff_lem_2 {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (n : Fin k → ℤ) :
    n ∈ finsetProdDef_6 γ ↔ ∀ l, ∏ i, γ l i ^ n i = 1 :=
  Iff.rfl

private theorem prod_eq_lem_140 {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (c : Fin m → G) :
    auxDef_8822 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} := by
  by_cases h : ∃ n₀ : Fin k → ℤ, ∀ l, ∏ i, γ l i ^ n₀ i = c l
  · obtain ⟨n₀, hn₀⟩ := h
    have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} =
        {n | n - n₀ ∈ finsetProdDef_6 γ} := by
      ext n
      simp only [Set.mem_ofPred_eq, prod_iff_lem_2]
      refine forall_congr' fun l => ?_
      simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hn₀ l,
        mul_inv_eq_one]
    rw [hC]
    exact aux_mem_lem_1155 n₀ _
  · have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn => h ⟨n, hn⟩
    rw [hC]
    exact aux_lem_29323

theorem aux_lem_22360 : iUnionIInterProdDef := by
  unfold iUnionIInterProdDef
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k m γ c
    exact prod_eq_lem_140 γ c
  · intro k ι _ E hE
    exact i_union_lem E hE
  · intro k ι _ E hE
    exact i_inter_lem_2 E hE

end aux_sym_5167.AuxNs191.AuxNs380
