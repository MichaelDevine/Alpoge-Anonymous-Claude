module

public import Proofs.Measure.MeasurableMeasureIntegrableLe14
public import Proofs.General.AuxLeLemmas25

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
theorem aux_lem_17288 (x : aux_sym_6440 L) : Antitone x.aux_sym_8847 := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def aux_sym_7026 (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem aux_eq_lem_14491 : aux_sym_7026 ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem aux_eq_lem_13907 (a : ℝ) : aux_sym_7026 a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem aux_eq_lem_10999 (a b : WithBot ℝ) : aux_sym_7026 (max a b) = aux_sym_7026 a ∩ aux_sym_7026 b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_lem_37 (a : WithBot ℝ) : MeasurableSet (aux_sym_7026 a) := by
  induction a <;> simp

abbrev auxDef_98 := WithBot ℝ × WithBot ℝ
def aux_sym_1413 (p : auxDef_98) : Set (ℝ × ℝ) := aux_sym_7026 p.1 ×ˢ aux_sym_7026 p.2
def aux_sym_161 (x y : aux_sym_6440 L) (p : auxDef_98) : L := x.aux_sym_8847 p.1 ⊓ y.aux_sym_8847 p.2

theorem measurable_lem_71 (p : auxDef_98) : MeasurableSet (aux_sym_1413 p) := (measurable_lem_37 _).prod (measurable_lem_37 _)
theorem aux_eq_lem_12814 (p q : auxDef_98) : aux_sym_1413 (p ⊔ q) = aux_sym_1413 p ∩ aux_sym_1413 q := by
  rw [aux_sym_1413, aux_sym_1413, aux_sym_1413, prod_inter_prod, ← aux_eq_lem_10999, ← aux_eq_lem_10999]; rfl
theorem aux_eq_lem_5321 (x y : aux_sym_6440 L) (p : auxDef_98) : (aux_decl_825 x y).real (aux_sym_1413 p) = val (aux_sym_161 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [aux_sym_1413, aux_sym_161, aux_eq_lem_14491, aux_eq_lem_13907, aux_eq_lem_11624, aux_eq_lem_12696, inf_top_eq,
    top_inf_eq, aux_eq_lem_1601, aux_eq_lem_4120, aux_eq_lem_8665]
  rw [univ_prod_univ, aux_eq_lem_11026, aux_sym_127]

theorem eq_of_finset_lem_214 (x y : aux_sym_6440 L) (s t : Finset auxDef_98) :
    s.sup (aux_sym_161 x y) ⊓ t.sup (aux_sym_161 x y) = (s ×ˢ t).sup fun q => aux_sym_161 x y (q.1 ⊔ q.2) :=
  of_finset_lem_206 x.aux_lem_17288 y.aux_lem_17288 s t

theorem i_union_eq_of_finset_lem_3 (x y : aux_sym_6440 L) {J : Type*} (s : Finset J) (p : J → auxDef_98) :
    val (s.sup fun j => aux_sym_161 x y (p j)) = (aux_decl_825 x y).real (⋃ j ∈ s, aux_sym_1413 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [aux_sym_7861.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => aux_sym_161 x y (p i)) ⊓ aux_sym_161 x y (p j) = s.sup fun i => aux_sym_161 x y (p i ⊔ p j) := by
      have := eq_of_finset_lem_214 x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, aux_sym_1413 (p i)) ∩ aux_sym_1413 (p j) = ⋃ i ∈ s, aux_sym_1413 (p i ⊔ p j) := by
      simp only [aux_eq_lem_12814, iUnion_inter]
    have h₁ := AuxStruct315.aux_sym_4634 (s.sup fun i => aux_sym_161 x y (p i)) (aux_sym_161 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := ⋃ i ∈ s, aux_sym_1413 (p i)) (measurable_lem_71 (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← aux_eq_lem_5321] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def AuxNs38 (x y : aux_sym_6440 L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset auxDef_98, U = s.sup (aux_sym_161 x y) ∧ A = ⋃ p ∈ s, aux_sym_1413 p

namespace AuxNs38
variable {x y : aux_sym_6440 L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem aux_decl_417 : AuxNs38 x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem aux_lem_25198 (p : auxDef_98) : AuxNs38 x y (aux_sym_161 x y p) (aux_sym_1413 p) := ⟨{p}, by simp, by simp⟩
theorem top : AuxNs38 x y ⊤ univ := by simpa [aux_sym_161, aux_sym_1413] using aux_lem_25198 (x := x) (y := y) (⊥, ⊥)
theorem aux_decl_213 (h : AuxNs38 x y U A) (h' : AuxNs38 x y V B) : AuxNs38 x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem aux_decl_208 (h : AuxNs38 x y U A) (h' : AuxNs38 x y V B) : AuxNs38 x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [eq_of_finset_lem_214, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [aux_eq_lem_12814, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem aux_lem_611 (h : AuxNs38 x y U A) : val U = (aux_decl_825 x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact i_union_eq_of_finset_lem_3 x y s id
theorem measurable_lem_2 (h : AuxNs38 x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_lem_71 p
theorem aux_sym_208 (h : AuxNs38 x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : aux_sym_6440 L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.aux_sym_8847 a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end AuxNs38

end aux_sym_6440
end aux_sym_4249
