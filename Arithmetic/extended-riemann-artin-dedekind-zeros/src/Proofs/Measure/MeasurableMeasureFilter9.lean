module
public import Proofs.Measure.MeasurableMeasureIntegrableLe66
public import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

def aux_sym_8847 (x : aux_sym_6440 L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem aux_eq_lem_11624 (x : aux_sym_6440 L) : x.aux_sym_8847 ⊥ = ⊤ := rfl
@[simp] theorem aux_eq_lem_12696 (x : aux_sym_6440 L) (a : ℝ) : x.aux_sym_8847 a = x.step a := rfl
theorem aux_lem_17288 (x : aux_sym_6440 L) : Antitone x.aux_sym_8847 := by
  intro a b h
  induction a <;> induction b <;> simp at h ⊢
  exact x.anti h

def aux_sym_7026 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem aux_eq_lem_14491 : aux_sym_7026 ⊥ = univ := by ext; simp [aux_sym_7026]
@[simp] theorem aux_eq_lem_13907 (a : ℝ) : aux_sym_7026 a = Ici a := by ext; simp [aux_sym_7026]
theorem aux_eq_lem_10999 (a b : WithBot ℝ) : aux_sym_7026 (max a b) = aux_sym_7026 a ∩ aux_sym_7026 b := by ext; simp [aux_sym_7026]
theorem measurable_lem_37 (a : WithBot ℝ) : MeasurableSet (aux_sym_7026 a) := by
  induction a <;> simp

abbrev auxDef_98 := WithBot ℝ × WithBot ℝ
def aux_sym_1413 (p : auxDef_98) : Set (ℝ × ℝ) := aux_sym_7026 p.1 ×ˢ aux_sym_7026 p.2
def aux_sym_161 (x y : aux_sym_6440 L) (p : auxDef_98) : L := x.aux_sym_8847 p.1 ⊓ y.aux_sym_8847 p.2

theorem measurable_lem_71 (p : auxDef_98) : MeasurableSet (aux_sym_1413 p) :=
  (measurable_lem_37 _).prod (measurable_lem_37 _)
theorem aux_eq_lem_12814 (p q : auxDef_98) : aux_sym_1413 (p ⊔ q) = aux_sym_1413 p ∩ aux_sym_1413 q := by
  rw [aux_sym_1413, aux_sym_1413, aux_sym_1413, prod_inter_prod, ← aux_eq_lem_10999, ← aux_eq_lem_10999]
  rfl
theorem aux_eq_lem_5321 (x y : aux_sym_6440 L) (p : auxDef_98) : (aux_decl_825 x y).real (aux_sym_1413 p) = val (aux_sym_161 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;>
    simp [aux_sym_1413, aux_sym_161, aux_eq_lem_11026, aux_sym_127, aux_eq_lem_8665, aux_eq_lem_4120, aux_eq_lem_1601, -Ici_prod_Ici]

theorem eq_of_finset_lem_214 (x y : aux_sym_6440 L) (s t : Finset auxDef_98) :
    s.sup (aux_sym_161 x y) ⊓ t.sup (aux_sym_161 x y) = (s ×ˢ t).sup fun q => aux_sym_161 x y (q.1 ⊔ q.2) :=
  of_finset_lem_206 x.aux_lem_17288 y.aux_lem_17288 s t

private theorem eq_of_finset_lem_268 (x y : aux_sym_6440 L) {J : Type*} (s : Finset J) (p : J → auxDef_98) (q : auxDef_98) :
    s.sup (fun j => aux_sym_161 x y (p j)) ⊓ aux_sym_161 x y q = s.sup fun j => aux_sym_161 x y (p j ⊔ q) := by
  classical
  simpa [Finset.sup_image, Finset.product_singleton, Finset.sup_map, Function.comp_def] using
    eq_of_finset_lem_214 x y (s.image p) {q}

private theorem i_union_eq_of_finset_lem (s t : Finset auxDef_98) :
    (⋃ p ∈ s, aux_sym_1413 p) ∩ (⋃ q ∈ t, aux_sym_1413 q) = ⋃ r ∈ s ×ˢ t, aux_sym_1413 (r.1 ⊔ r.2) := by
  ext z
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_product, aux_eq_lem_12814, exists_prop, Prod.exists]
  aesop

theorem i_union_eq_of_finset_lem_3 (x y : aux_sym_6440 L) {J : Type*} (s : Finset J) (p : J → auxDef_98) :
    val (s.sup fun j => aux_sym_161 x y (p j)) = (aux_decl_825 x y).real (⋃ j ∈ s, aux_sym_1413 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [aux_sym_7861.val_bot]
  | insert k s hk ih =>
    have m := Finset.measurableSet_biUnion s fun j _ => measurable_lem_71 (p j)
    have h₁ := AuxStruct315.aux_sym_4634 (aux_sym_161 x y (p k)) (s.sup fun j => aux_sym_161 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := aux_sym_1413 (p k)) m
      (measure_ne_top _ _) (measure_ne_top _ _)
    have h₃ := ih fun j => p j ⊔ p k
    have e : aux_sym_1413 (p k) ∩ ⋃ j ∈ s, aux_sym_1413 (p j) = ⋃ j ∈ s, aux_sym_1413 (p j ⊔ p k) := by
      simp only [inter_iUnion₂, aux_eq_lem_12814, inter_comm]
    rw [inf_comm, eq_of_finset_lem_268] at h₁
    rw [e, ← h₃, aux_eq_lem_5321, ← ih p] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    linarith

def AuxNs38 (x y : aux_sym_6440 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset auxDef_98, U = s.sup (aux_sym_161 x y) ∧ A = ⋃ p ∈ s, aux_sym_1413 p

namespace AuxNs38
variable {x y : aux_sym_6440 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem aux_decl_417 : AuxNs38 x y ⊥ ∅ := ⟨∅, by simp, by simp⟩
theorem aux_lem_25198 (p : auxDef_98) : AuxNs38 x y (aux_sym_161 x y p) (aux_sym_1413 p) := ⟨{p}, by simp, by simp⟩
theorem top : AuxNs38 x y ⊤ univ := ⟨{(⊥, ⊥)}, by simp [aux_sym_161], by simp [aux_sym_1413]⟩
theorem aux_decl_213 (h : AuxNs38 x y U A) (h' : AuxNs38 x y V B) : AuxNs38 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem aux_decl_208 (h : AuxNs38 x y U A) (h' : AuxNs38 x y V B) : AuxNs38 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun r => r.1 ⊔ r.2, ?_, ?_⟩
  · rw [eq_of_finset_lem_214, Finset.sup_image]; rfl
  · rw [i_union_eq_of_finset_lem, Finset.set_biUnion_finset_image]
theorem aux_lem_611 (h : AuxNs38 x y U A) : val U = (aux_decl_825 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  simpa using i_union_eq_of_finset_lem_3 x y s id
theorem measurable_lem_2 (h : AuxNs38 x y U A) : MeasurableSet A := by
  obtain ⟨s, -, rfl⟩ := h
  exact Finset.measurableSet_biUnion s fun p _ => measurable_lem_71 p
theorem aux_sym_208 (h : AuxNs38 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  exact Finset.sup_induction (p := (· ∈ 𝒜)) bot (fun _ ha _ hb => 𝒜.sup_mem ha hb)
    fun ⟨a, b⟩ _ => 𝒜.inf_mem (by induction a <;> simp [top, hx]) (by induction b <;> simp [top, hy])
end AuxNs38

end aux_sym_6440
end aux_sym_4249
