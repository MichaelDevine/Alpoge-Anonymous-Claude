module

public import Proofs.Measure.MeasurableMeasureIntegrable117
public import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440
open aux_sym_10020
namespace Flat
variable {L : Type*} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : aux_sym_6440 L} {A B : Set Ω} {S T : L}

theorem aux_sym_9184.aux_lem_392 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 A T) : S = T := by
  have h := congrArg (fun w : aux_sym_6440 L => w.step 1) (Flat.aux_lem_392 hS.rep hT.rep)
  simpa only [aux_eq_lem_7326 _ one_pos le_rfl] using h

theorem aux_sym_9184.congr (hS : Φ.aux_sym_9184 A S) (h : A = B) : Φ.aux_sym_9184 B S := h ▸ hS

theorem aux_sym_2786 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : aux_sym_9799 x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.aux_lem_392 h (Flat.aux_sym_256 Φ)

theorem aux_sym_10934 (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : AuxNs5301 x y z := by
  rw [(aux_sym_2786 hx hy).aux_sym_6701, Φ.aux_sym_4277 hz hx, Φ.aux_sym_4277 hz hy]
  simp [integral_neg]

theorem aux_lem_27710 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : aux_sym_9799 x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.aux_sym_8596 hx).neg (Φ.memLp hx).neg
  rw [(aux_sym_2786 hx hy').aux_eq_lem_3966 h (aux_sym_10934 hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem aux_lem_29552 (Φ : Flat L ν) : Φ.aux_sym_9184 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := aux_lem_13146 Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra aux_sym_8036
    have aux_sym_6589 := AuxStruct315.strict (bot_lt_iff_ne_bot.2 aux_sym_8036)
    rw [hS.aux_lem_611, aux_sym_7861.val_bot] at aux_sym_6589
    simp at aux_sym_6589
  exact e ▸ hS

theorem aux_lem_18087 (Φ : Flat L ν) : Φ.aux_sym_9184 univ ⊤ := by
  obtain ⟨S, hS⟩ := aux_lem_13146 Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra aux_sym_8036
    have aux_sym_6589 := AuxStruct315.strict (lt_top_iff_ne_top.2 aux_sym_8036)
    rw [hS.aux_lem_611, aux_eq_lem_9729 Φ] at aux_sym_6589
    exact lt_irrefl (aux_sym_127 L) aux_sym_6589
  exact e ▸ hS

theorem aux_sym_9184.of_finset_lem {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.aux_sym_9184 (E j) (U j)) : Φ.aux_sym_9184 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_29552 Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).aux_decl_213 (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem aux_sym_9184.aux_lem_330 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.aux_decl_208 hT).congr (inter_compl_self A)).aux_lem_392 (aux_lem_29552 Φ))
    (((hS.aux_decl_213 hT).congr (union_compl_self A)).aux_lem_392 (aux_lem_18087 Φ))

theorem aux_sym_9184.split {U : L} (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 Aᶜ T) (hU : Φ.aux_sym_9184 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.aux_decl_208 hS).aux_decl_213 (hU.aux_decl_208 hT)).congr (inter_union_compl B A)).aux_lem_392 hU).symm

theorem of_measurable_lem_9 (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.aux_sym_9184 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← aux_sym_6440.ext (funext fun a => (aux_lem_13132 hy a).aux_lem_392 (h a))]
  exact hy

theorem aux_sym_366 (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.aux_sym_366 c) := by
  refine of_measurable_lem_9 ((Φ.aux_sym_8596 hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [aux_sym_3903]
  refine (aux_lem_13132 hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem AuxNs3561.measurable_measure_exists_lem {L : Type*} [aux_sym_7861 L] {J : Type} [Fintype J] {x x' : J → aux_sym_6440 L}
    (h : AuxNs3561 x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : AuxNs3561 (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.aux_sym_2786 j, (h.aux_sym_2786 j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.aux_sym_10934 i k
    · exact (h.aux_sym_10934 i k).symm
    · exact ⟨(h.aux_sym_10934 i k).1.symm, (h.aux_sym_10934 i k).2.symm⟩
    · exact ⟨(h.aux_sym_10934 i k).2.symm, (h.aux_sym_10934 i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.aux_lem_3230
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.aux_lem_27710 (hΦ (.inl j)) (hΦ (.inr j)) (h.aux_sym_2786 j)⟩⟩

end aux_sym_4249.aux_sym_6440
