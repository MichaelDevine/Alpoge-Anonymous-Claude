import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.ValuationContinuousNs

variable {K : Type} [Field K]

def auxDef_7353 (f : K → Bool) : Prop :=
  f 0 = true ∧ f 1 = true ∧ (∀ x y, f x = true → f y = true → f (x + y) = true) ∧
    (∀ x y, f x = true → f y = true → f (x * y) = true) ∧ (∀ x, f x = true → f (-x) = true) ∧
      ∀ x, f x = true ∨ f x⁻¹ = true

def auxDef_5633 (f : K → Bool) (hf : auxDef_7353 f) : ValuationSubring K where
  carrier := {x | f x = true}
  zero_mem' := hf.1
  one_mem' := hf.2.1
  add_mem' := fun {a b} ha hb => hf.2.2.1 a b ha hb
  mul_mem' := fun {a b} ha hb => hf.2.2.2.1 a b ha hb
  neg_mem' := fun {a} ha => hf.2.2.2.2.1 a ha
  mem_or_inv_mem' := hf.2.2.2.2.2

theorem aux_iff_lem_1066 (f : K → Bool) (hf : auxDef_7353 f) (x : K) :
    x ∈ auxDef_5633 f hf ↔ f x = true :=
  Iff.rfl

noncomputable def aux_decl_155 (O : ValuationSubring K) : K → Bool := fun x => @decide (x ∈ O) (Classical.dec _)

theorem aux_iff_lem_1805 (O : ValuationSubring K) (x : K) : aux_decl_155 O x = true ↔ x ∈ O := by
  simp [aux_decl_155]

theorem aux_iff_lem_1315 (O : ValuationSubring K) (x : K) : aux_decl_155 O x = false ↔ x ∉ O := by
  simp [aux_decl_155]

theorem aux_lem_23330 (O : ValuationSubring K) : auxDef_7353 (aux_decl_155 O) := by
  simp only [auxDef_7353, aux_iff_lem_1805]
  exact ⟨O.zero_mem, O.one_mem, fun x y => O.add_mem x y, fun x y => O.mul_mem x y, fun x => O.neg_mem x, O.mem_or_inv_mem⟩

theorem aux_iff_lem_27 (O : ValuationSubring K) (b : K) : O.valuation b < 1 ↔ b = 0 ∨ b⁻¹ ∉ O := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← O.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  simp only [hb, false_or, inv_le_one₀ h0, not_le]

theorem aux_lem_811 : IsClosed {f : K → Bool | auxDef_7353 f} := by
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  simp only [auxDef_7353, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine (isClosed_discrete {true} |>.preimage (hc 0)).inter
    ((isClosed_discrete {true} |>.preimage (hc 1)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => ?_).inter (isClosed_iInter fun x => ?_)))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x + y))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x * y))))
  · exact (isClosed_discrete {t : Bool × Bool | t.1 = true → t.2 = true}).preimage ((hc x).prodMk (hc (-x)))
  · exact ((isClosed_discrete {true}).preimage (hc x)).union ((isClosed_discrete {true}).preimage (hc x⁻¹))

end aux_sym_5167.AuxNs5216.ValuationContinuousNs

namespace aux_sym_5167.AuxNs5216

open ValuationContinuousNs in
theorem aux_lem_9668 : finsetDef_4 := by
  intro K ι _ A B h
  let U : ι → Set (K → Bool) := fun i =>
    (⋂ a ∈ A i, {f | f a = true}) ∩ ⋂ b ∈ B i, {f | b = 0 ∨ f b⁻¹ = false}
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_biInter_finset fun a _ => (isOpen_discrete {true}).preimage (hc a)).inter
      (isOpen_biInter_finset fun b _ => (isOpen_discrete {t : Bool | b = 0 ∨ t = false}).preimage (hc b⁻¹))
  have hcov : {f : K → Bool | auxDef_7353 f} ⊆ ⋃ i, U i := by
    intro f hf
    obtain ⟨i, hA, hB⟩ := h (auxDef_5633 f hf)
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iInter₂.2 fun a ha => hA a ha, Set.mem_iInter₂.2 fun b hb => ?_⟩
    have := (aux_iff_lem_27 _ b).1 (hB b hb)
    simpa [aux_iff_lem_1066] using this
  obtain ⟨s, hs⟩ := aux_lem_811.isCompact.elim_finite_subcover U hU hcov
  refine ⟨s, fun O => ?_⟩
  obtain ⟨i, hi, hf⟩ := Set.mem_iUnion₂.1 (hs (aux_lem_23330 O))
  refine ⟨i, hi, fun a ha => (aux_iff_lem_1805 O a).1 (Set.mem_iInter₂.1 hf.1 a ha), fun b hb => ?_⟩
  rw [aux_iff_lem_27]
  have := Set.mem_iInter₂.1 hf.2 b hb
  simpa [aux_iff_lem_1315] using this

end aux_sym_5167.AuxNs5216
