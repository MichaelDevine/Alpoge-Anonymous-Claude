module

public import Proofs.Measure.MeasurePrimeFilterLe14
public import Proofs.Measure.MeasurableMeasureTendsto4
import Proofs.Submodule.SubmoduleLinearMapAlgHom8
import Proofs.LinearMap.LinearMapTendstoNhdsLe2
import Proofs.Matrix.MatrixSubmoduleRingHom6

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

namespace AuxStruct92
omit [DecidableEq B] in
private theorem aux_sym_6655 (P : aux_sym_5591) : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := by
  unfold aux_sym_5591.aux_sym_2331 aux_sym_4028; measurability

omit [DecidableEq B] in
private theorem aux_sym_9425 (P : aux_sym_5591) : MeasurableSet (P.aux_sym_7723 : Set (AuxNs34 B)) := by
  unfold aux_sym_5591.aux_sym_7723 aux_sym_5591.auxDef_3263 aux_sym_4028; measurability

variable (X : AuxStruct92 p Ω j κ)
theorem measurable_iff_lem_3 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.linearMapDef_4 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Sub.linearMapDef_4 (X.e E) S ≤ S :=
  (measurable_iff_lem X.C).choose_spec
theorem aux_le_lem_6520 (P : aux_sym_5591) : X.AuxNs187 P ≤ X.M P :=
  X.C.aux_le_lem_9417 ((aux_sym_6655 P).diff (aux_sym_9425 P)) (aux_sym_6655 P) Set.diff_subset.eventuallyLE
abbrev aux_sym_5046 (P : aux_sym_5591) : aux_sym_3844.{0} (aux_sym_7328 p) := Ω.auxDef_626 (X.AuxNs187 P) (X.M P) (X.aux_le_lem_6520 P)
abbrev aux_sym_79 (P : aux_sym_5591) (S : Ω.Sub Unit) : (X.aux_sym_5046 P).Sub Unit := auxDef_14174 (X.aux_le_lem_6520 P) Unit S
def aux_sym_242 (P : aux_sym_5591) (D : ℕ) (ω : AuxNs34 B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem aux_le_lem_5037 {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.aux_le_lem_9417 hE hF h.eventuallyLE

private theorem eq_of_measurable_lem_12 {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).linearMapDef_4 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measurable_iff_lem_3.2.2.2.1 F hF, ← Sub.aux_eq_lem_2636, ← X.measurable_iff_lem_3.2.1 E F hE hF,
    X.measurable_iff_lem_3.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toAuxStruct26.subalgebraDef_25) (E : Set (AuxNs34 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).linearMapDef_4 f ≤ X.C.cell E

variable {X} in
private theorem Stab.aux_lem_4 {f : Ω.toAuxStruct26.subalgebraDef_25} {E F : Set (AuxNs34 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.measurable_fld_2 _ _ hE.1 hF.1]
    exact le_inf (((Sub.aux_lem_23800 f).monotone_l inf_le_left).trans hE.2)
      (((Sub.aux_lem_23800 f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.aux_lem_9 {f : Ω.toAuxStruct26.subalgebraDef_25} {E F : Set (AuxNs34 B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.measurable_fld_5 _ _ hE.1 hF.1, (Sub.aux_lem_23800 f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem i_inter_mem_of_finset_lem {f : Ω.toAuxStruct26.subalgebraDef_25} {E : B → Set (AuxNs34 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.fld_1812]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).aux_lem_4 ih

private theorem i_union_mem_of_finset_lem_3 {f : Ω.toAuxStruct26.subalgebraDef_25} {E : B → Set (AuxNs34 B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.aux_eq_lem_8136, (Sub.aux_lem_23800 f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).aux_lem_9 ih

private theorem of_measurable_lem_5 {f : Ω.toAuxStruct26.subalgebraDef_25} {E : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.measurable_iff_lem_3.2.2.2.1 E hE, ← Sub.aux_eq_lem_2636, h.eq]; exact AuxNs6302.aux_le_lem_6203 _ _⟩

private theorem mem_of_measurable_lem_2 (P : aux_sym_5591) {f : Ω.toAuxStruct26.subalgebraDef_25}
    (aux_sym_6589 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (aux_sym_4028 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).linearMapDef_4 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ aux_sym_4028 ω β} := fun β a =>
    X.of_measurable_lem_5 (by unfold aux_sym_4028; measurability)
      (aux_sym_6589 {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.aux_sym_2331 := by
    convert X.i_inter_mem_of_finset_lem (fun β => (v β P.A).aux_lem_4 (x β 0)) Finset.univ using 1
    ext; simp [aux_sym_5591.aux_sym_2331]
  have hK : X.Stab f (P.aux_sym_2331 \ P.aux_sym_7723) := by
    convert hM.aux_lem_4 (X.i_union_mem_of_finset_lem_3 (fun β => (v β (P.A + P.Δ)).aux_lem_9 (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [aux_sym_5591.aux_sym_2331, aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem aux_sym_10782 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) :
    X.e E ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  show _ ∧ _ from ⟨(X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 (aux_sym_6655 P)) E hE,
    (X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 ((aux_sym_6655 P).diff (aux_sym_9425 P))) E hE⟩

private theorem le_of_measurable_lem_17 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.aux_sym_7723 ⊆ F) : X.aux_sym_79 P (X.C.cell E) ≤ X.aux_sym_79 P (X.C.cell F) := by
  refine (SubmoduleAlgHomNs3.aux_iff_lem_1004 _).2 ?_
  rw [AuxStruct92.M, AuxStruct92.AuxNs187, ← X.C.measurable_fld_2 _ _ hE (aux_sym_6655 P), ← X.C.measurable_fld_2 _ _ hF (aux_sym_6655 P),
    ← X.C.measurable_fld_5 _ _ (hF.inter (aux_sym_6655 P)) ((aux_sym_6655 P).diff (aux_sym_9425 P))]
  refine X.aux_le_lem_5037 (hE.inter (aux_sym_6655 P)) ((hF.inter (aux_sym_6655 P)).union ((aux_sym_6655 P).diff (aux_sym_9425 P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.aux_sym_7723
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def aux_sym_4369 (P : aux_sym_5591) (E : Set (AuxNs34 B)) : (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25 :=
  SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (X.e E)

private theorem eq_of_measurable_lem_9 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) :
    Sub.linearMapDef_4 (X.aux_sym_4369 P E) ⊤ = X.aux_sym_79 P (X.C.cell E) := by
  rw [aux_sym_4369, ← SubmoduleAlgHomNs3.aux_eq_lem_12557 (X.aux_le_lem_6520 P), SubmoduleAlgHomNs3.aux_eq_lem_15863 (X.aux_sym_10782 P hE) le_rfl,
    show (X.M P).linearMapDef_4 (X.e E) = _ from X.eq_of_measurable_lem_12 hE (aux_sym_6655 P)]
  exact le_antisymm (X.le_of_measurable_lem_17 P (hE.inter (aux_sym_6655 P)) hE fun _ h => h.1.1)
    (X.le_of_measurable_lem_17 P hE (hE.inter (aux_sym_6655 P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem eq_zero_of_measurable_lem_3 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (h : E ∩ P.aux_sym_7723 ⊆ ∅) : X.aux_sym_4369 P E = 0 :=
  AuxNs6302.aux_iff_lem_1954.1 <| by
    rw [X.eq_of_measurable_lem_9 P hE]
    exact le_bot_iff.1 ((X.le_of_measurable_lem_17 P hE .empty h).trans_eq
      (by rw [X.C.aux_eq_lem_8136]; exact aux_eq_lem_7548 _ _))

private theorem eq_of_measurable_lem_23 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.aux_sym_4369 P (E ∩ F) = X.aux_sym_4369 P E * X.aux_sym_4369 P F := by
  rw [aux_sym_4369, aux_sym_4369, aux_sym_4369, X.measurable_iff_lem_3.2.1 E F hE hF, SubmoduleAlgHomNs3.aux_sym_10662 (X.aux_sym_10782 P hE) (X.aux_sym_10782 P hF)]

private theorem eq_of_measurable_lem_6 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.aux_sym_4369 P (E ∪ F) = X.aux_sym_4369 P E + X.aux_sym_4369 P F := by
  rw [aux_sym_4369, aux_sym_4369, aux_sym_4369, X.measurable_iff_lem_3.2.2.1 E F hE hF h, SubmoduleAlgHomNs3.aux_eq_lem_4112 (X.aux_sym_10782 P hE) (X.aux_sym_10782 P hF)]

private theorem eq_of_measurable_lem_21 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.aux_sym_7723 = F ∩ P.aux_sym_7723) : X.aux_sym_4369 P E = X.aux_sym_4369 P F := by
  have k : ∀ G, MeasurableSet G → X.aux_sym_4369 P G = X.aux_sym_4369 P (G ∩ P.aux_sym_7723) := fun G hG => by
    rw [← add_zero (X.aux_sym_4369 P (G ∩ P.aux_sym_7723)), ← X.eq_zero_of_measurable_lem_3 P (hG.diff (aux_sym_9425 P)) fun _ h => h.1.2 h.2,
      ← X.eq_of_measurable_lem_6 P (hG.inter (aux_sym_9425 P)) (hG.diff (aux_sym_9425 P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def aux_sym_347 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : Set (AuxNs34 B) :=
  {ω | ∃ h ∈ H, ∀ β, aux_sym_242 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_107 (D : ℕ) : Measurable fun (ω : AuxNs34 B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_108 (D : ℕ) (k : B → ℤ) : MeasurableSet (aux_sym_5190 (p := p) D k) :=
  measurable_lem_107 (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_100 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (aux_sym_347 p P D H) :=
  measurable_lem_107 (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def aux_sym_5807 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_eq_lem_16107 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) :
    aux_sym_347 p P D {h} = aux_sym_5190 (p := p) D (aux_sym_5807 p P D h) := by
  ext; simp only [aux_sym_347, aux_sym_5190, aux_sym_5807, aux_sym_242, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lem_25466 (P : aux_sym_5591) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (aux_sym_347 p P D H) (aux_sym_347 p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, aux_sym_10896⟩ ⟨b, hb, aux_sym_8738⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((aux_sym_10896 β).symm.trans (aux_sym_8738 β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : aux_sym_5591) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem aux_mem_lem_1436 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} (hω : ω ∈ P.aux_sym_7723) :
    ω ∈ aux_sym_347 p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold aux_sym_4028 at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (aux_sym_242 (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold aux_sym_242 <;> omega

omit [Fact p.Prime] in
private theorem aux_eq_lem_358 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    aux_sym_347 p P D (H ∩ box B p P D) ∩ P.aux_sym_7723 = aux_sym_347 p P D H ∩ P.aux_sym_7723 := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := aux_mem_lem_1436 P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem sum_eq_of_finset_lem_162 (P : aux_sym_5591) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.aux_sym_4369 P (aux_sym_347 p P D {h}) = X.aux_sym_4369 P (aux_sym_347 p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.eq_zero_of_measurable_lem_3 P (measurable_lem_100 P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.eq_of_measurable_lem_6 P (measurable_lem_100 P D _)
      (measurable_lem_100 P D _) (aux_lem_25466 P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [aux_sym_347, or_and_right, exists_or]

private theorem aux_mem_lem_1423 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) (ne : X.aux_sym_4369 P (aux_sym_347 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.eq_zero_of_measurable_lem_3 P (measurable_lem_100 P D _) ?_)
  rw [← aux_eq_lem_358, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def aux_sym_5798 (P : aux_sym_5591) (D : ℕ) : (B → ℕ) →₀ (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25 :=
  Finsupp.onFinset (box B p P D) (fun h => X.aux_sym_4369 P (aux_sym_347 p P D {h})) (X.aux_mem_lem_1423 P D)

private theorem sum_eq_lem_877 (P : aux_sym_5591) (D : ℕ) : (X.aux_sym_5798 P D).sum (fun _ f => f) = 1 := by
  rw [aux_sym_5798, Finsupp.onFinset_sum _ fun _ => rfl, X.sum_eq_of_finset_lem_162,
    X.eq_of_measurable_lem_21 P (measurable_lem_100 P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨aux_mem_lem_1436 P D h.2, h.2⟩⟩),
    aux_sym_4369, X.measurable_iff_lem_3.1, SubmoduleAlgHomNs3.aux_sym_324]

private def aux_sym_5325 (P : aux_sym_5591) (D : ℕ) : AuxNs3239 (X.aux_sym_5046 P) (B → ℕ) where
  π := X.aux_sym_5798 P D
  idem h := (X.eq_of_measurable_lem_23 P (measurable_lem_100 P D _) (measurable_lem_100 P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  aux_sym_8686 h h' ne := (X.eq_of_measurable_lem_23 P (measurable_lem_100 P D _) (measurable_lem_100 P D _)).symm.trans (by
    rw [(aux_lem_25466 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.eq_zero_of_measurable_lem_3 P .empty Set.inter_subset_left)
  total := X.sum_eq_lem_877 P D

private theorem aux_eq_lem_3683 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) :
    (X.aux_sym_5325 P D).π h = SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (X.e (aux_sym_5190 (p := p) D (aux_sym_5807 p P D h))) :=
  congrArg (SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) ∘ X.e) (aux_eq_lem_16107 P D h)

private theorem aux_eq_lem_8023 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    (X.aux_sym_5325 P D).aux_sym_60 H = X.aux_sym_79 P (X.C.cell (aux_sym_347 p P D H)) := by
  classical
  have e : (X.aux_sym_5325 P D).aux_sym_297 H = ∑ h ∈ box B p P D, if h ∈ H then X.aux_sym_4369 P (aux_sym_347 p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.aux_mem_lem_1423 P D) fun _ => ite_self _
  rw [AuxNs3239.aux_sym_60, e, ← Finset.sum_filter, X.sum_eq_of_finset_lem_162,
    X.eq_of_measurable_lem_21 P (measurable_lem_100 P D _) (measurable_lem_100 P D H) (by
      rw [← aux_eq_lem_358 P D H]; congr 2; ext; simp [and_comm]),
    X.eq_of_measurable_lem_9 P (measurable_lem_100 P D H)]

private theorem aux_lem_2543 (P : aux_sym_5591) {D : ℕ} {F : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → Ω.toAuxStruct26.subalgebraDef_25}
    (hF : X.auxDef_4079 D F) (keep : ∀ ξ, F ξ ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P)) :
    ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25,
      (∀ ξ, SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (F ξ) = aux_sym_2167 co ξ) ∧
      ∀ I h h', (X.aux_sym_5325 P D).π h' * co I * (X.aux_sym_5325 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β := by
  refine SubmoduleAlgHomNs3.aux_lem_30607 (X.aux_sym_5325 P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, aux_sym_6589⟩ := hF (aux_sym_5807 p P D h) (aux_sym_5807 p P D h')
  have aux_sym_2765 := fun k => X.aux_sym_10782 P (measurable_lem_108 (p := p) D k)
  have m : ∀ I, co I ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) := SubmoduleAlgHomNs3.aux_lem_381 co
    (submoduleSubalgebraDef_5 _ _).toSubmodule fun ξ => by
      rw [← aux_sym_6589, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (aux_sym_2765 _) (keep ξ)) (aux_sym_2765 _)
  refine ⟨co.mapRange (SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P)) SubmoduleAlgHomNs3.aux_sym_2933,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [aux_sym_5807] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.aux_eq_lem_3683, X.aux_eq_lem_3683, ← SubmoduleAlgHomNs3.aux_sym_10662 (aux_sym_2765 _) (keep ξ),
      ← SubmoduleAlgHomNs3.aux_sym_10662 (mul_mem (aux_sym_2765 _) (keep ξ)) (aux_sym_2765 _), aux_sym_6589, SubmoduleAlgHomNs3.aux_eq_lem_620 _ _ m]

private theorem aux_eq_zero_lem_1165 {D c : ℕ} {f : Ω.toAuxStruct26.subalgebraDef_25} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).linearMapDef_4 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (aux_sym_5190 (p := p) D k') * f * X.e (aux_sym_5190 (p := p) D k) = 0 := by
  have aux_sym_7331 : ∀ a : ℝ, MeasurableSet {ω : AuxNs34 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine AuxNs6302.aux_iff_lem_1954.1 (le_bot_iff.1 ?_)
  rw [Sub.aux_eq_lem_2636, Sub.aux_eq_lem_2636, X.measurable_iff_lem_3.2.2.2.1 _ (measurable_lem_108 D k)]
  refine ((Sub.aux_lem_23800 _).monotone_l (((Sub.aux_lem_23800 f).monotone_l
    (X.aux_le_lem_5037 (measurable_lem_108 D k) (aux_sym_7331 (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.eq_of_measurable_lem_12 (measurable_lem_108 D k') (aux_sym_7331 _), ← X.C.aux_eq_lem_8136]
  refine X.aux_le_lem_5037 ((measurable_lem_108 D k').inter (aux_sym_7331 _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end AuxStruct92

namespace AuxNs4275
variable {X : AuxStruct92 p Ω j κ} {D c : ℕ} (u : AuxNs4275 X D c) (P : aux_sym_5591)
private theorem aux_mem_lem_628 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    (u.U ξ).1 ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  X.mem_of_measurable_lem_2 P (u.measurable_fld ξ) fun β a => (u.fld_968 ξ β a).le

private theorem aux_lem_242 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    (u.U ξ)⁻¹.1 ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  X.mem_of_measurable_lem_2 P (fun F hF => (u.measurable_fld ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.fld_968 ξ β a]
    rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]

private def auxDef_5770 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25ˣ :=
  SubmoduleAlgHomNs3.auxDef_3030 (u.U ξ) (u.aux_mem_lem_628 P ξ) (u.aux_lem_242 P ξ)

private theorem aux_eq_zero_lem_223 (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.aux_sym_5325 P D).π h' * ((u.auxDef_5770 P ε)⁻¹ * (u.auxDef_5770 P ξ)⁻¹ * u.auxDef_5770 P (ξ + ε)).1 * (X.aux_sym_5325 P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.aux_lem_242 P ε) (u.aux_lem_242 P ξ)) (u.aux_mem_lem_628 P _)
  have : ((u.auxDef_5770 P ε)⁻¹ * (u.auxDef_5770 P ξ)⁻¹ * u.auxDef_5770 P (ξ + ε)).1 =
      SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [SubmoduleAlgHomNs3.aux_sym_10662 (mul_mem (u.aux_lem_242 P ε) (u.aux_lem_242 P ξ)) (u.aux_mem_lem_628 P _),
      SubmoduleAlgHomNs3.aux_sym_10662 (u.aux_lem_242 P ε) (u.aux_lem_242 P ξ)]; rfl
  rw [X.aux_eq_lem_3683, X.aux_eq_lem_3683, this, ← SubmoduleAlgHomNs3.aux_sym_10662 (X.aux_sym_10782 P (AuxStruct92.measurable_lem_108 D _)) w,
    ← SubmoduleAlgHomNs3.aux_sym_10662 (mul_mem (X.aux_sym_10782 P (AuxStruct92.measurable_lem_108 D _)) w)
      (X.aux_sym_10782 P (AuxStruct92.measurable_lem_108 D _)),
    X.aux_eq_zero_lem_1165 (u.aux_sym_7843 ξ ε β) (by simp only [AuxStruct92.aux_sym_5807]; omega), SubmoduleAlgHomNs3.aux_sym_2933]
end AuxNs4275

theorem aux_lem_6461 {X : AuxStruct92 p Ω j κ} {D c : ℕ} (u : AuxNs4275 X D c) (P : aux_sym_5591) :
    ∃ w : AuxNs218 (X.aux_sym_5046 P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1) := by
  obtain ⟨co, aux_sym_8282, hh⟩ := X.aux_lem_2543 P u.poly (u.aux_mem_lem_628 P)
  obtain ⟨aux_sym_9011, h_step_50177, hh'⟩ := X.aux_lem_2543 P u.fld_1833 (u.aux_lem_242 P)
  exact ⟨⟨X.aux_sym_5325 P D, u.auxDef_5770 P, Units.ext ((congrArg (fun v : Ω.toAuxStruct26.subalgebraDef_25ˣ =>
      SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) v.1) u.zero).trans SubmoduleAlgHomNs3.aux_sym_324), co, aux_sym_9011, aux_sym_8282, h_step_50177,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.aux_eq_zero_lem_223 P⟩,
    X.aux_eq_lem_8023 P D, fun ξ S hS => SubmoduleAlgHomNs3.aux_eq_lem_15863 (u.aux_mem_lem_628 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lt_lem_779 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} {β : B} {h : ℕ}
    (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [AuxStruct92.aux_sym_242] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, aux_sym_5591.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem aux_eq_lem_2000 (D : ℕ) (d : B → ℕ) (β : B) :
    aux_sym_8177 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold aux_sym_8177; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_6042 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ aux_sym_8177 p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, aux_eq_lem_2000]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_7572 (P : aux_sym_5591) {D s : ℕ} (hs : s ≤ p ^ D) {ω : AuxNs34 B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - aux_sym_8177 p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have aux_sym_1323 : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have aux_sym_7167 : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have aux_sym_1247 : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (aux_lt_lem_779 P D e)
  have aux_sym_8407 : (h : ℝ) ≤ aux_sym_8177 p j D d β * (p : ℝ) ^ D := by
    simpa using aux_le_lem_6042 (c := 0) D (by simpa using l.1)
  have aux_sym_6691 : aux_sym_8177 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [aux_eq_lem_2000, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace AuxNs2314
variable {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c s : ℕ} {w : AuxNs218 M j c} {η : ℝ} (g : AuxNs2314 w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem aux_eq_lem_192 : g.lift ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 ((g.aux_sym_5371 ⊥).trans (by rw [aux_eq_zero_lem_1398, mul_zero]))
end AuxNs2314

private theorem AuxStruct92.aux_eq_lem_3370 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) : X.aux_sym_79 P ⊤ = ⊤ :=
  top_unique ((SubmoduleAlgHomNs3.aux_eq_lem_12557 _).symm.trans_le ((auxDef_14174 _ Unit).mono le_top))

private theorem AuxStruct92.aux_le_lem_4024 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (S : Ω.Sub Unit) : aux_sym_6360 (X.aux_sym_79 P S) ≤ 1 := by
  have t : aux_sym_6360 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.fld_1812, ← aux_eq_lem_4150, X.C.measurable_fld_7 _ .univ, X.law, aux_sym_8265]; simp
  refine (SubmoduleAlgHomNs3.aux_lem_26527 _ S).trans_le ?_
  linarith [aux_sym_4351.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    aux_sym_4351.monotone (bot_le : ⊥ ≤ S ⊓ X.AuxNs187 P), aux_eq_zero_lem_1398 (M := Ω) (ι := Unit)]

private theorem sum_eq_of_finset_lem_20 (T : Finset B) (ω : AuxNs34 B) : aux_sym_378 (aux_sym_4076 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [aux_sym_378, aux_sym_4076, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D c s : ℕ} {η : ℝ} {w : AuxNs218 (X.aux_sym_5046 P) j (c + 1)}
  (g : AuxNs2314 w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_le_lem_3 (d : B → ℕ) :
    MeasurableSet (P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}) :=
  (AuxStruct92.aux_sym_9425 P).inter (by unfold aux_sym_5591.y; measurability)

include hw
private theorem le_of_measurable_lem_13 {H : Set (B → ℕ)} {F : Set (AuxNs34 B)} (hF : MeasurableSet F)
    (h : AuxStruct92.aux_sym_347 p P D H ∩ P.aux_sym_7723 ⊆ F) : w.G.aux_sym_60 H ≤ X.aux_sym_79 P (X.C.cell F) :=
  (hw H).trans_le (X.le_of_measurable_lem_17 P (AuxStruct92.measurable_lem_100 P D H) hF h)

private theorem aux_sym_4615 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux_sym_60 {d} ≤
      g.lift (X.aux_sym_79 P (X.C.cell (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}))) :=
  (g.aux_sym_6609 d).trans (g.mono (le_of_measurable_lem_13 hw (measurable_le_lem_3 d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => aux_le_lem_7572 P hs (e β) (l β)⟩))

private theorem aux_sym_10040 (hs : s ≤ p ^ D) (E : Set (AuxNs34 B)) (hE : MeasurableSet E) :
    g.lift (X.aux_sym_79 P (X.C.cell E)) ≤
      g.a.G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.aux_sym_4507 {h | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}).trans
      (g.a.G.aux_le_lem_365 fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => aux_le_lem_7572 P hs (e β) (l β)⟩))
  rw [hw]
  refine X.le_of_measurable_lem_17 P hE (AuxStruct92.measurable_lem_100 P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := AuxStruct92.aux_mem_lem_1436 P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    aux_sym_8177 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, aux_sym_8407, aux_sym_6691⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold aux_sym_5591.y aux_sym_4028 at *; linarith
  refine hd (AuxNs6302.aux_iff_lem_1954.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.aux_eq_lem_14439, ← AuxNs3239.aux_sym_60]
  refine (aux_sym_4615 g hw hs d).trans_eq ?_
  rw [this, X.C.aux_eq_lem_8136, show X.aux_sym_79 P ⊥ = ⊥ from aux_eq_lem_7548 _ _, g.aux_eq_lem_192]

private theorem move (u : AuxNs4275 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - aux_sym_8177 p j D d β)) :
    (g.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 g.a.T (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)) ≤
      g.lift (X.aux_sym_79 P (X.Y z (aux_sym_4076 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [aux_sym_4076], X.aux_sym_6181,
      Set.eq_univ_of_forall (s := {ω : AuxNs34 B | a ≤ aux_sym_378 (aux_sym_4076 ∅) 0 ω}) fun ω => by
        simpa [aux_sym_378, aux_sym_4076] using ha, X.C.fld_1812, X.aux_eq_lem_3370,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have aux_sym_3102 : MeasurableSet {ω : AuxNs34 B | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω} :=
    measurableSet_le measurable_const (by unfold aux_sym_378; fun_prop)
  have incl : AuxStruct92.aux_sym_347 p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.aux_sym_7723 ⊆
      P.aux_sym_2331 ∩ {ω | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - aux_sym_8177 p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (aux_lt_lem_779 P D (e β))).2
      have h2 := aux_le_lem_6042 D (l β)
      unfold aux_sym_5591.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, sum_eq_of_finset_lem_20]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.aux_lem_23800 _).monotone_l
    (le_of_measurable_lem_13 hw ((AuxStruct92.aux_sym_6655 P).inter aux_sym_3102) incl)).trans ?_))
  rw [hU _ _ (X.aux_le_lem_5037 ((AuxStruct92.aux_sym_6655 P).inter aux_sym_3102) (AuxStruct92.aux_sym_6655 P) Set.inter_subset_left)]
  refine (auxDef_14174 _ Unit).mono (((Sub.aux_lem_23800 _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.aux_sym_6181]; exact X.aux_le_lem_5037 ((AuxStruct92.aux_sym_6655 P).inter aux_sym_3102) aux_sym_3102 Set.inter_subset_right
end Mod

theorem eventually_filter_nonempty_lem_2 (X : AuxStruct92 p Ω j κ) {P : aux_sym_5591} (hP : P.AuxNs149 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (AuxNs4275 X D c) → Nonempty (AuxNs462 X P D) := by
  have h_step_1397 : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.aux_sym_7269]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos h_step_1397 _))
  obtain ⟨s, hs⟩ := aux_exists_lem_496 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := aux_lem_6461 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.aux_sym_79 P S)
    mono := g.mono.comp (auxDef_14174 _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.aux_sym_79 P (S ⊓ S') = X.aux_sym_79 P S ⊓ X.aux_sym_79 P S' from
        aux_eq_lem_16121 (X.aux_le_lem_6520 P) (by rw [Sub.aux_eq_lem_16223]; exact h), g.lift_inf]
    fld_2696 := fun S => congrArg g.lift (SubmoduleAlgHomNs3.aux_eq_lem_6125 _ S)
    lift_top := by simp only [X.aux_eq_lem_3370, g.lift_top]
    fld_1967 := fun S => (SubmoduleAlgHomNs3.aux_lem_26527 _ S).symm.trans_le (g.fld_1967 _)
    aux_sym_5371 := fun S => (g.aux_sym_5371 _).trans (by
      rw [← SubmoduleAlgHomNs3.aux_lem_26527 (X.aux_le_lem_6520 P) S]; nlinarith [X.aux_le_lem_4024 P S])
    top := top g hw hs'
    aux_sym_4615 := aux_sym_4615 g hw hs'
    aux_sym_10040 := aux_sym_10040 g hw hs'
    move := move g hw u (by omega) hU }⟩

end aux_sym_4249.AuxNs4096.AuxNs5507
