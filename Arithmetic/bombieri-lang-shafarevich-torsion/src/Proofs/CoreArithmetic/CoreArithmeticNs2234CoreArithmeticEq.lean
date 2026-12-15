import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.CoreArithmeticNs2234

variable {K : Type} [Field K]

def IsCoreArithmeticEqPred1554 (f : K → Bool) : Prop :=
  f 0 = true ∧ f 1 = true ∧ (∀ x y, f x = true → f y = true → f (x + y) = true) ∧
    (∀ x y, f x = true → f y = true → f (x * y) = true) ∧ (∀ x, f x = true → f (-x) = true) ∧
      ∀ x, f x = true ∨ f x⁻¹ = true

def coreArithmeticDef_1168 (f : K → Bool) (hf : IsCoreArithmeticEqPred1554 f) : ValuationSubring K where
  carrier := {x | f x = true}
  zero_mem' := hf.1
  one_mem' := hf.2.1
  add_mem' := fun {a b} ha hb => hf.2.2.1 a b ha hb
  mul_mem' := fun {a b} ha hb => hf.2.2.2.1 a b ha hb
  neg_mem' := fun {a} ha => hf.2.2.2.2.1 a ha
  mem_or_inv_mem' := hf.2.2.2.2.2

theorem core_arithmetic_iff_lem_546 (f : K → Bool) (hf : IsCoreArithmeticEqPred1554 f) (x : K) :
    x ∈ coreArithmeticDef_1168 f hf ↔ f x = true :=
  Iff.rfl

noncomputable def convex_measure_prop_of_measurable_lem_4 (O : ValuationSubring K) : K → Bool := fun x => @decide (x ∈ O) (Classical.dec _)

theorem core_arithmetic_iff_lem_910 (O : ValuationSubring K) (x : K) : convex_measure_prop_of_measurable_lem_4 O x = true ↔ x ∈ O := by
  simp [convex_measure_prop_of_measurable_lem_4]

theorem core_arithmetic_iff_lem_666 (O : ValuationSubring K) (x : K) : convex_measure_prop_of_measurable_lem_4 O x = false ↔ x ∉ O := by
  simp [convex_measure_prop_of_measurable_lem_4]

theorem val_iff_lem_354 (O : ValuationSubring K) : IsCoreArithmeticEqPred1554 (convex_measure_prop_of_measurable_lem_4 O) := by
  simp only [IsCoreArithmeticEqPred1554, core_arithmetic_iff_lem_910]
  exact ⟨O.zero_mem, O.one_mem, fun x y => O.add_mem x y, fun x y => O.mul_mem x y, fun x => O.neg_mem x, O.mem_or_inv_mem⟩

theorem val_iff_lem_4 (O : ValuationSubring K) (b : K) : O.valuation b < 1 ↔ b = 0 ∨ b⁻¹ ∉ O := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← O.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  simp only [hb, false_or, inv_le_one₀ h0, not_le]

theorem cont_closed_abs_eq_lem : IsClosed {f : K → Bool | IsCoreArithmeticEqPred1554 f} := by
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  simp only [IsCoreArithmeticEqPred1554, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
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

end Arithmetic2.WittSubspaceNs904.CoreArithmeticNs2234

namespace Arithmetic2.WittSubspaceNs904

open CoreArithmeticNs2234 in
theorem core_arithmetic_eq_lem_7538 : ValStruct := by
  intro K ι _ A B h
  let U : ι → Set (K → Bool) := fun i =>
    (⋂ a ∈ A i, {f | f a = true}) ∩ ⋂ b ∈ B i, {f | b = 0 ∨ f b⁻¹ = false}
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_biInter_finset fun a _ => (isOpen_discrete {true}).preimage (hc a)).inter
      (isOpen_biInter_finset fun b _ => (isOpen_discrete {t : Bool | b = 0 ∨ t = false}).preimage (hc b⁻¹))
  have hcov : {f : K → Bool | IsCoreArithmeticEqPred1554 f} ⊆ ⋃ i, U i := by
    intro f hf
    obtain ⟨i, hA, hB⟩ := h (coreArithmeticDef_1168 f hf)
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iInter₂.2 fun a ha => hA a ha, Set.mem_iInter₂.2 fun b hb => ?_⟩
    have := (val_iff_lem_4 _ b).1 (hB b hb)
    simpa [core_arithmetic_iff_lem_546] using this
  obtain ⟨s, hs⟩ := cont_closed_abs_eq_lem.isCompact.elim_finite_subcover U hU hcov
  refine ⟨s, fun O => ?_⟩
  obtain ⟨i, hi, hf⟩ := Set.mem_iUnion₂.1 (hs (val_iff_lem_354 O))
  refine ⟨i, hi, fun a ha => (core_arithmetic_iff_lem_910 O a).1 (Set.mem_iInter₂.1 hf.1 a ha), fun b hb => ?_⟩
  rw [val_iff_lem_4]
  have := Set.mem_iInter₂.1 hf.2 b hb
  simpa [core_arithmetic_iff_lem_666] using this

end Arithmetic2.WittSubspaceNs904
