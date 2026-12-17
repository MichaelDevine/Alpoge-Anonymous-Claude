module

public import Proofs.Measure.MeasurableMeasureIntegrableEq10
public import Proofs.Measure.MeasureIntegrableIntegral28

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440
open aux_sym_10020
namespace Flat
variable {L : Type*} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : aux_sym_6440 L} {A B : Set Ω} {S T : L}

theorem aux_sym_9184.aux_lem_392 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 A T) : S = T := le_antisymm (hS.mono hT subset_rfl) (hT.mono hS subset_rfl)

theorem aux_sym_9184.congr (hS : Φ.aux_sym_9184 A S) (h : A = B) : Φ.aux_sym_9184 B S := h ▸ hS

theorem aux_sym_2786 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : aux_sym_9799 x y := by
  have := Φ.add hx hy
  simp only [add_neg_cancel] at this
  exact aux_lem_392 this Φ.aux_sym_256

theorem aux_sym_10934 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : AuxNs5301 x y z := by
  rw [(aux_sym_2786 hx hy).aux_sym_6701, Φ.aux_sym_4277 hz hx, Φ.aux_sym_4277 hz hy]
  simp only [mul_neg, integral_neg, add_neg_cancel]

theorem aux_lem_27710 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : aux_sym_9799 x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨u, hu⟩ := Φ.ex (Φ.aux_sym_8596 hx).neg (Φ.memLp hx).neg
  rwa [(aux_sym_2786 hx hu).aux_eq_lem_3966 h (aux_sym_10934 hx hu hy)]

variable [IsFiniteMeasure ν]
theorem aux_lem_29552 (Φ : Flat L ν) : Φ.aux_sym_9184 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := Φ.aux_lem_13146 .empty
  rwa [← aux_sym_7861.aux_eq_lem_16269 (a := S) (by rw [hS.aux_lem_611, measureReal_empty])]

theorem aux_lem_18087 (Φ : Flat L ν) : Φ.aux_sym_9184 univ ⊤ := by
  obtain ⟨S, hS⟩ := Φ.aux_lem_13146 .univ
  rwa [← aux_sym_7861.aux_eq_lem_10454 (a := S) (by rw [hS.aux_lem_611, Φ.aux_eq_lem_9729])]

theorem aux_sym_9184.of_finset_lem {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L} (h : ∀ j ∈ s, Φ.aux_sym_9184 (E j) (U j)) :
    Φ.aux_sym_9184 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.aux_lem_29552
  | insert j s _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert]
    exact (h j (Finset.mem_insert_self j s)).aux_decl_213 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_sym_9184.aux_lem_330 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 Aᶜ T) : IsCompl S T :=
  ⟨disjoint_iff.2 (((hS.aux_decl_208 hT).congr (inter_compl_self A)).aux_lem_392 Φ.aux_lem_29552),
    codisjoint_iff.2 (((hS.aux_decl_213 hT).congr (union_compl_self A)).aux_lem_392 Φ.aux_lem_18087)⟩

theorem aux_sym_9184.split {U : L} (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 Aᶜ T) (hU : Φ.aux_sym_9184 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  hU.aux_lem_392 (((hU.aux_decl_208 hS).aux_decl_213 (hU.aux_decl_208 hT)).congr (inter_union_compl B A))

theorem of_measurable_lem_9 (hf : Measurable f) (h2 : MemLp f 2 ν) (h : ∀ a, Φ.aux_sym_9184 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨u, hu⟩ := Φ.ex hf h2
  rwa [show x = u from aux_sym_6440.ext (funext fun a => (h a).aux_lem_392 (aux_lem_13132 hu a))]

theorem aux_sym_366 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.aux_sym_366 c) :=
  of_measurable_lem_9 ((Φ.aux_sym_8596 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a =>
    (aux_lem_13132 hx (a - c)).congr (by ext ω; simp)
end Flat

theorem AuxNs3561.measurable_measure_exists_lem {L : Type*} [aux_sym_7861 L] {J : Type} [Fintype J] {x x' : J → aux_sym_6440 L} (h : AuxNs3561 x x') :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν) (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have H : AuxNs3561 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨fun j => ?_, fun i j => ?_⟩
    · cases j with
      | inl j => exact h.aux_sym_2786 j
      | inr j => exact (h.aux_sym_2786 j).symm
    · rcases i with i | i <;> rcases j with j | j
      exacts [h.aux_sym_10934 i j, (h.aux_sym_10934 i j).symm, (h.aux_sym_10934 i j).imp AuxNs5301.symm AuxNs5301.symm,
        (h.aux_sym_10934 i j).symm.imp AuxNs5301.symm AuxNs5301.symm]
  obtain ⟨ν, fin, Φ, rep⟩ := H.aux_lem_3230
  exact ⟨_, _, ν, fin, Φ, fun j ω => ω (.inl j), fun j =>
    ⟨rep (.inl j), Flat.aux_lem_27710 (rep (.inl j)) (rep (.inr j)) (h.aux_sym_2786 j)⟩⟩

end aux_sym_4249.aux_sym_6440
