import Mathlib

namespace AuxNs288.aux_sym_9369.aux_sym_318

open Complex MeasureTheory

private lemma aux_mem_lem_2011 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

private lemma aux_eq_lem_13194 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_step_8671 : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (QuotientAddGroup.mk (Quotient.out r + ⟨(m : G), h_step_8671 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [QuotientAddGroup.mk_add]
  have h0 : (QuotientAddGroup.mk (⟨(m : G), h_step_8671 m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

private noncomputable def auxDef_815 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, aux_mem_lem_2011 Λ M a⟩)

private noncomputable def aux_sym_8823 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_step_8671 : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), h_step_8671 p.2.2⟩
  invFun := auxDef_815 Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (aux_eq_lem_13194 Λ M h_step_8671 r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), h_step_8671 m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), h_step_8671 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [aux_eq_lem_13194 Λ M h_step_8671 r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

theorem sum_eq_of_complex_lem_28 {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_step_8671 : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' : Summable ((fun a : Λ ↦ h a) ∘ aux_sym_8823 Λ M h_step_8671) :=
    (Equiv.summable_iff (aux_sym_8823 Λ M h_step_8671) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (aux_sym_8823 Λ M h_step_8671).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((aux_sym_8823 Λ M h_step_8671 c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

end AuxNs288.aux_sym_9369.aux_sym_318
