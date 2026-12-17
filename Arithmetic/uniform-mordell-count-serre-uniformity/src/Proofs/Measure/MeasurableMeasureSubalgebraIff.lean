module

public import Proofs.Measure.MeasurePrimeFilterLe
public import Proofs.Measure.MeasurableMeasureTendsto
import Proofs.Submodule.SubmoduleAlgHomSubalgebra
import Proofs.LinearMap.LinearMapTendstoNhdsLe
import Proofs.Matrix.MatrixLinearMapRingHom11

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

namespace AuxStruct92
variable (X : AuxStruct92 p Ω j κ)
theorem measurable_iff_lem_3 : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.linearMapDef_4 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.AuxNs6352 S ↔ ∀ E, MeasurableSet E → Sub.linearMapDef_4 (X.e E) S ≤ S := (measurable_iff_lem X.C).choose_spec
theorem aux_le_lem_6520 (P : aux_sym_5591) : X.AuxNs187 P ≤ X.M P :=
  X.C.aux_le_lem_9417 (P.measurable_lem_72.diff P.measurable_lem_13) P.measurable_lem_72 Set.sdiff_subset.eventuallyLE
abbrev aux_sym_5046 (P : aux_sym_5591) : aux_sym_3844.{0} (aux_sym_7328 p) := Ω.auxDef_626 (X.AuxNs187 P) (X.M P) (X.aux_le_lem_6520 P)
abbrev aux_sym_79 (P : aux_sym_5591) (S : Ω.Sub Unit) : (X.aux_sym_5046 P).Sub Unit := auxDef_14174 (X.aux_le_lem_6520 P) Unit S
def aux_sym_242 (P : aux_sym_5591) (D : ℕ) (ω : AuxNs34 B) (β : B) : ℤ := ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem aux_le_lem_5037 {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    X.C.cell E ≤ X.C.cell F := X.C.aux_le_lem_9417 hE hF h.eventuallyLE

private theorem eq_of_measurable_lem_12 {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).linearMapDef_4 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.measurable_iff_lem_3.2.2.2.1 F hF, ← Sub.aux_eq_lem_2636, ← X.measurable_iff_lem_3.2.1 E F hE hF, X.measurable_iff_lem_3.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toAuxStruct26.subalgebraDef_25) (E : Set (AuxNs34 B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).linearMapDef_4 f ≤ X.C.cell E

variable {X} in
private theorem Stab.aux_lem_4 {f : Ω.toAuxStruct26.subalgebraDef_25} {E F : Set (AuxNs34 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [X.C.measurable_fld_2 E F hE.1 hF.1]
  exact le_inf ((AuxNs6302.aux_le_lem_3456 f inf_le_left).trans hE.2) ((AuxNs6302.aux_le_lem_3456 f inf_le_right).trans hF.2)

variable {X} in
private theorem Stab.aux_lem_9 {f : Ω.toAuxStruct26.subalgebraDef_25} {E F : Set (AuxNs34 B)} (hE : X.Stab f E) (hF : X.Stab f F) :
    X.Stab f (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [X.C.measurable_fld_5 E F hE.1 hF.1]
  exact (Sub.aux_lem_23800 f).l_sup.trans_le (sup_le_sup hE.2 hF.2)

private theorem i_inter_mem_of_finset_lem {f : Ω.toAuxStruct26.subalgebraDef_25} {E : B → Set (AuxNs34 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨MeasurableSet.univ, le_top.trans X.C.fld_1812.ge⟩
  | insert β s _ ih => simpa only [Finset.set_biInter_insert] using (hE β).aux_lem_4 ih

private theorem i_union_mem_of_finset_lem_3 {f : Ω.toAuxStruct26.subalgebraDef_25} {E : B → Set (AuxNs34 B)} (hE : ∀ β, X.Stab f (E β)) (s : Finset B) :
    X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    exact ⟨MeasurableSet.empty, by rw [X.C.aux_eq_lem_8136]; exact (Sub.aux_lem_23800 f).l_bot.le⟩
  | insert β s _ ih => simpa only [Finset.set_biUnion_insert] using (hE β).aux_lem_9 ih

private theorem of_measurable_lem_5 {f : Ω.toAuxStruct26.subalgebraDef_25} {E : Set (AuxNs34 B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E := by
  refine ⟨hE, ?_⟩
  rw [← X.measurable_iff_lem_3.2.2.2.1 E hE, ← Sub.aux_eq_lem_2636, h.eq]
  exact AuxNs6302.aux_le_lem_6203 _ _

omit [Fintype B] [DecidableEq B] in
private theorem measurable_lem_126 (β : B) : Measurable fun ω : AuxNs34 B => (ω β).1 := (measurable_pi_apply β).fst
omit [Fintype B] [DecidableEq B] in
private theorem measurable_lem_40 (β : B) : Measurable fun ω : AuxNs34 B => (ω β).2 := (measurable_pi_apply β).snd

private theorem mem_of_measurable_lem_2 (P : aux_sym_5591) {f : Ω.toAuxStruct26.subalgebraDef_25}
    (aux_sym_6589 : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (aux_sym_4028 ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).linearMapDef_4 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) := by
  have aux_sym_8367 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ aux_sym_4028 ω β} := fun β a =>
    have hF : MeasurableSet {v : B → ℝ | a ≤ v β} := measurableSet_le measurable_const (measurable_pi_apply β)
    X.of_measurable_lem_5 (measurable_lem_27 hF) (aux_sym_6589 _ hF)
  have aux_sym_10903 : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (measurable_lem_40 β), hx β a⟩
  have hM : X.Stab f P.aux_sym_2331 := by
    convert X.i_inter_mem_of_finset_lem (fun β => (aux_sym_8367 β P.A).aux_lem_4 (aux_sym_10903 β 0)) Finset.univ using 1
    ext ω
    simp [aux_sym_5591.aux_sym_2331]
  have hK : X.Stab f (P.aux_sym_2331 \ P.aux_sym_7723) := by
    convert hM.aux_lem_4 (X.i_union_mem_of_finset_lem_3 (fun β => (aux_sym_8367 β (P.A + P.Δ)).aux_lem_9 (aux_sym_10903 β P.R)) Finset.univ) using 1
    ext ω
    simp only [aux_sym_5591.aux_sym_2331, aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_union]
    refine and_congr_right fun h => ⟨fun h' => ?_, fun ⟨β, hβ⟩ h' => ?_⟩
    · by_contra ne
      simp only [not_exists, not_or, not_le] at ne
      exact h' ⟨fun β => ⟨(h β).1, (ne β).1⟩, fun β => ⟨(h β).2, (ne β).2⟩⟩
    · exact hβ.elim (h'.1 β).2.not_ge (h'.2 β).2.not_ge
  exact ⟨hM.2, hK.2⟩

private theorem aux_sym_10782 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) : X.e E ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  ⟨(X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 P.measurable_lem_72) E hE,
    (X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 (P.measurable_lem_72.diff P.measurable_lem_13)) E hE⟩

private theorem le_of_measurable_lem_17 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.aux_sym_7723 ⊆ F) : X.aux_sym_79 P (X.C.cell E) ≤ X.aux_sym_79 P (X.C.cell F) := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hK := hM.diff P.measurable_lem_13
  rw [SubmoduleAlgHomNs3.aux_iff_lem_1004, M, AuxNs187, ← X.C.measurable_fld_2 _ _ hE hM, ← X.C.measurable_fld_2 _ _ hF hM,
    ← X.C.measurable_fld_5 _ _ (hF.inter hM) hK]
  refine X.aux_le_lem_5037 (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ P.aux_sym_7723
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

private def aux_sym_4369 (P : aux_sym_5591) (E : Set (AuxNs34 B)) : (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25 := SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (X.e E)

private theorem eq_of_measurable_lem_9 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) :
    Sub.linearMapDef_4 (X.aux_sym_4369 P E) ⊤ = X.aux_sym_79 P (X.C.cell E) := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have cut : (X.M P).linearMapDef_4 (X.e E) = X.C.cell (E ∩ P.aux_sym_2331) := X.eq_of_measurable_lem_12 hE hM
  rw [← SubmoduleAlgHomNs3.aux_eq_lem_12557 (X.aux_le_lem_6520 P), aux_sym_4369, SubmoduleAlgHomNs3.aux_eq_lem_15863 (X.aux_sym_10782 P hE) le_rfl, cut]
  exact le_antisymm (X.le_of_measurable_lem_17 P (hE.inter hM) hE fun ω hω => hω.1.1)
    (X.le_of_measurable_lem_17 P hE (hE.inter hM) fun ω hω => ⟨hω.1, fun β => ⟨(hω.2.1 β).1, (hω.2.2 β).1⟩⟩)

private theorem eq_zero_of_measurable_lem_3 (P : aux_sym_5591) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) (h : E ∩ P.aux_sym_7723 ⊆ ∅) : X.aux_sym_4369 P E = 0 := by
  rw [← AuxNs6302.aux_iff_lem_1954, X.eq_of_measurable_lem_9 P hE, ← le_bot_iff, ← aux_eq_lem_7548 (X.aux_le_lem_6520 P) Unit, ← X.C.aux_eq_lem_8136]
  exact X.le_of_measurable_lem_17 P hE .empty h

private theorem eq_of_measurable_lem_23 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    X.aux_sym_4369 P (E ∩ F) = X.aux_sym_4369 P E * X.aux_sym_4369 P F := by
  rw [aux_sym_4369, X.measurable_iff_lem_3.2.1 E F hE hF, SubmoduleAlgHomNs3.aux_sym_10662 (X.aux_sym_10782 P hE) (X.aux_sym_10782 P hF), aux_sym_4369, aux_sym_4369]

private theorem eq_of_measurable_lem_6 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : X.aux_sym_4369 P (E ∪ F) = X.aux_sym_4369 P E + X.aux_sym_4369 P F := by
  rw [aux_sym_4369, X.measurable_iff_lem_3.2.2.1 E F hE hF h, SubmoduleAlgHomNs3.aux_eq_lem_4112 (X.aux_sym_10782 P hE) (X.aux_sym_10782 P hF), aux_sym_4369, aux_sym_4369]

private theorem eq_of_measurable_lem_21 (P : aux_sym_5591) {E F : Set (AuxNs34 B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ P.aux_sym_7723 = F ∩ P.aux_sym_7723) : X.aux_sym_4369 P E = X.aux_sym_4369 P F := by
  have hR : MeasurableSet (P.aux_sym_7723 : Set (AuxNs34 B)) := P.measurable_lem_13
  have cut : ∀ E, MeasurableSet E → X.aux_sym_4369 P E = X.aux_sym_4369 P (E ∩ P.aux_sym_7723) := fun E hE => by
    conv_lhs => rw [← Set.inter_union_sdiff E P.aux_sym_7723]
    rw [X.eq_of_measurable_lem_6 P (hE.inter hR) (hE.diff hR) (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right),
      X.eq_zero_of_measurable_lem_3 P (hE.diff hR) fun ω hω => hω.1.2 hω.2, add_zero]
  rw [cut E hE, cut F hF, h]

variable (p) in
private def aux_sym_347 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : Set (AuxNs34 B) := {ω | ∃ h ∈ H, ∀ β, aux_sym_242 (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_108 (D : ℕ) (k : B → ℤ) : MeasurableSet (aux_sym_5190 (p := p) D k) := by
  have m : Measurable fun (ω : AuxNs34 B) β => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
    Measurable.of_eval fun β => ((measurable_lem_126 β).mul_const _).floor
  exact m (MeasurableSet.of_discrete (s := {k' | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_lem_100 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (aux_sym_347 p P D H) := by
  have m : Measurable (aux_sym_242 (p := p) P D : AuxNs34 B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurable_lem_126 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p) in
private def aux_sym_5807 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) : B → ℤ := fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_eq_lem_16107 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) : aux_sym_347 p P D {h} = aux_sym_5190 (p := p) D (aux_sym_5807 p P D h) := by
  ext ω
  simp only [aux_sym_347, aux_sym_5190, aux_sym_5807, aux_sym_242, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact forall_congr' fun β => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_eq_lem_7400 (P : aux_sym_5591) (D : ℕ) (H H' : Set (B → ℕ)) :
    aux_sym_347 p P D (H ∪ H') = aux_sym_347 p P D H ∪ aux_sym_347 p P D H' := by
  ext ω
  simp only [aux_sym_347, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or]

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lem_25466 (P : aux_sym_5591) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (aux_sym_347 p P D H) (aux_sym_347 p P D H') := by
  rw [Set.disjoint_left]
  rintro ω ⟨a, ha, aux_sym_10896⟩ ⟨b, hb, aux_sym_8738⟩
  obtain rfl : a = b := funext fun β => Nat.cast_injective (R := ℤ) ((aux_sym_10896 β).symm.trans (aux_sym_8738 β))
  exact Set.disjoint_left.1 h ha hb

variable (p B) in
private def box (P : aux_sym_5591) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem aux_mem_lem_1436 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} (hω : ω ∈ P.aux_sym_7723) : ω ∈ aux_sym_347 p P D (box B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have aux_sym_5639 : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have aux_sym_6589 := hω.1 β
    have hx := hω.2 β
    simp only [aux_sym_4028] at aux_sym_6589
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [aux_sym_6589.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [aux_sym_6589.2, hx.1]) hq)⟩
  refine ⟨fun β => (aux_sym_242 (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_), fun β => ?_⟩
  · have := aux_sym_5639 β
    rw [Finset.mem_range, aux_sym_242]
    omega
  · have := aux_sym_5639 β
    simp only [aux_sym_242]
    omega

omit [Fact p.Prime] in
private theorem aux_eq_lem_358 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    aux_sym_347 p P D (H ∩ box B p P D) ∩ P.aux_sym_7723 = aux_sym_347 p P D H ∩ P.aux_sym_7723 := by
  refine Set.Subset.antisymm (fun ω ⟨⟨h, hh, e⟩, hω⟩ => ⟨⟨h, hh.1, e⟩, hω⟩) fun ω ⟨⟨h, hh, e⟩, hω⟩ => ?_
  obtain ⟨h', hh', e'⟩ := aux_mem_lem_1436 (p := p) P D hω
  obtain rfl : h = h' := funext fun β => Nat.cast_injective (R := ℤ) ((e β).symm.trans (e' β))
  exact ⟨⟨h, ⟨hh, hh'⟩, e⟩, hω⟩

private theorem sum_eq_of_finset_lem_162 (P : aux_sym_5591) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.aux_sym_4369 P (aux_sym_347 p P D {h}) = X.aux_sym_4369 P (aux_sym_347 p P D s) := by
  induction s using Finset.induction_on with
  | empty => exact (X.eq_zero_of_measurable_lem_3 P (measurable_lem_100 P D _) fun ω ⟨⟨h, hh, _⟩, _⟩ => by simp at hh).symm
  | insert h s hs ih =>
    rw [Finset.sum_insert hs, ih, Finset.coe_insert, Set.insert_eq, aux_eq_lem_7400, X.eq_of_measurable_lem_6 P
      (measurable_lem_100 P D _) (measurable_lem_100 P D _) (aux_lem_25466 P D (Set.disjoint_singleton_left.2 hs))]

private theorem aux_mem_lem_1423 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) (ne : X.aux_sym_4369 P (aux_sym_347 p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hh
  refine ne (X.eq_zero_of_measurable_lem_3 P (measurable_lem_100 P D _) ?_)
  rw [← aux_eq_lem_358]
  rintro ω ⟨⟨h', ⟨rfl, hb⟩, -⟩, -⟩
  exact hh hb

private def aux_sym_5798 (P : aux_sym_5591) (D : ℕ) : (B → ℕ) →₀ (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25 :=
  Finsupp.onFinset (box B p P D) (fun h => X.aux_sym_4369 P (aux_sym_347 p P D {h})) (X.aux_mem_lem_1423 P D)

private theorem sum_eq_lem_877 (P : aux_sym_5591) (D : ℕ) : (X.aux_sym_5798 P D).sum (fun _ f => f) = 1 := by
  rw [aux_sym_5798, Finsupp.onFinset_sum _ fun _ => rfl, sum_eq_of_finset_lem_162,
    X.eq_of_measurable_lem_21 P (measurable_lem_100 P D _) .univ, aux_sym_4369, X.measurable_iff_lem_3.1, SubmoduleAlgHomNs3.aux_sym_324]
  rw [Set.univ_inter, Set.inter_eq_right]
  exact fun ω => aux_mem_lem_1436 P D

private def aux_sym_5325 (P : aux_sym_5591) (D : ℕ) : AuxNs3239 (X.aux_sym_5046 P) (B → ℕ) where
  π := X.aux_sym_5798 P D
  idem h := (X.eq_of_measurable_lem_23 P (measurable_lem_100 P D _) (measurable_lem_100 P D _)).symm.trans (by rw [Set.inter_self]; rfl)
  aux_sym_8686 h h' ne := (X.eq_of_measurable_lem_23 P (measurable_lem_100 P D _) (measurable_lem_100 P D _)).symm.trans (by
    rw [(aux_lem_25466 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.eq_zero_of_measurable_lem_3 P .empty Set.inter_subset_left)
  total := X.sum_eq_lem_877 P D

private theorem aux_eq_lem_3683 (P : aux_sym_5591) (D : ℕ) (h : B → ℕ) :
    (X.aux_sym_5325 P D).π h = SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (X.e (aux_sym_5190 (p := p) D (aux_sym_5807 p P D h))) := by
  rw [← aux_eq_lem_16107]
  rfl

private theorem aux_eq_lem_8023 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) :
    (X.aux_sym_5325 P D).aux_sym_60 H = X.aux_sym_79 P (X.C.cell (aux_sym_347 p P D H)) := by
  classical
  have pr : (X.aux_sym_5325 P D).aux_sym_297 H = X.aux_sym_4369 P (aux_sym_347 p P D H) := by
    change (X.aux_sym_5798 P D).sum _ = _
    rw [aux_sym_5798, Finsupp.onFinset_sum _ fun _ => by simp, ← Finset.sum_filter, sum_eq_of_finset_lem_162]
    refine X.eq_of_measurable_lem_21 P (measurable_lem_100 P D _) (measurable_lem_100 P D _) ?_
    rw [← aux_eq_lem_358 P D H, Finset.coe_filter, Set.inter_comm H]
    rfl
  rw [AuxNs3239.aux_sym_60, pr, X.eq_of_measurable_lem_9 P (measurable_lem_100 P D H)]

private theorem aux_lem_2543 (P : aux_sym_5591) {D : ℕ} {F : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p) → Ω.toAuxStruct26.subalgebraDef_25} (hF : X.auxDef_4079 D F)
    (keep : ∀ ξ, F ξ ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P)) :
    ∃ co : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25, (∀ ξ, SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (F ξ) = aux_sym_2167 co ξ) ∧
      ∀ I h h', (X.aux_sym_5325 P D).π h' * co I * (X.aux_sym_5325 P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β := by
  refine SubmoduleAlgHomNs3.aux_lem_30607 (X.aux_sym_5325 P D) _ (fun I h h' => ∀ β, h' β * p ^ j β = h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β)
    fun h h' => ?_
  obtain ⟨co, supp, val⟩ := hF (aux_sym_5807 p P D h) (aux_sym_5807 p P D h')
  have m := X.aux_sym_10782 P (measurable_lem_108 (p := p) D (aux_sym_5807 p P D h))
  have m' := X.aux_sym_10782 P (measurable_lem_108 (p := p) D (aux_sym_5807 p P D h'))
  have mem : ∀ I, co I ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
    SubmoduleAlgHomNs3.aux_lem_381 (p := p) co (Subalgebra.toSubmodule _) fun ξ =>
      (Subalgebra.mem_toSubmodule _).2 (val ξ ▸ mul_mem (mul_mem m' (keep ξ)) m)
  refine ⟨co.mapRange _ SubmoduleAlgHomNs3.aux_sym_2933, fun I hI β => ?_, fun ξ => ?_⟩
  · have := supp I (Finsupp.support_mapRange hI) β
    simp only [aux_sym_5807] at this
    zify
    linear_combination -this
  · rw [SubmoduleAlgHomNs3.aux_eq_lem_620 _ co mem, ← val, SubmoduleAlgHomNs3.aux_sym_10662 (mul_mem m' (keep ξ)) m, SubmoduleAlgHomNs3.aux_sym_10662 m' (keep ξ), aux_eq_lem_3683, aux_eq_lem_3683]

private theorem aux_eq_zero_lem_1165 {D c : ℕ} {f : Ω.toAuxStruct26.subalgebraDef_25} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).linearMapDef_4 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) : X.e (aux_sym_5190 (p := p) D k') * f * X.e (aux_sym_5190 (p := p) D k) = 0 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have m : ∀ a : ℝ, MeasurableSet {ω : AuxNs34 B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (measurable_lem_126 β)
  have up : X.C.cell (aux_sym_5190 (p := p) D k) ≤ X.C.cell {ω | k β / (p : ℝ) ^ D ≤ (ω β).1} :=
    X.aux_le_lem_5037 (measurable_lem_108 D k) (m _) fun ω hω => (div_le_iff₀ hq).2 (hω β ▸ Int.floor_le _)
  rw [← AuxNs6302.aux_iff_lem_1954, Sub.aux_eq_lem_2636, Sub.aux_eq_lem_2636, X.measurable_iff_lem_3.2.2.2.1 _ (measurable_lem_108 D k),
    ← le_bot_iff]
  refine (AuxNs6302.aux_le_lem_3456 _ ((AuxNs6302.aux_le_lem_3456 f up).trans (hf _))).trans ?_
  rw [X.eq_of_measurable_lem_12 (measurable_lem_108 D k') (m _), ← X.C.aux_eq_lem_8136]
  refine X.aux_le_lem_5037 ((measurable_lem_108 D k').inter (m _)) .empty fun ω hω => ?_
  have low : k β / (p : ℝ) ^ D - c / (p : ℝ) ^ D ≤ (ω β).1 := hω.2
  rw [← sub_div, div_le_iff₀ hq] at low
  have : k β - c ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ := Int.le_floor.2 (by exact_mod_cast low)
  rw [hω.1 β] at this
  omega
end AuxStruct92

namespace AuxNs4275
variable {X : AuxStruct92 p Ω j κ} {D c : ℕ} (u : AuxNs4275 X D c) (P : aux_sym_5591)
private theorem aux_mem_lem_628 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (u.U ξ).1 ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  X.mem_of_measurable_lem_2 P (u.measurable_fld ξ) fun β a => (u.fld_968 ξ β a).le

private theorem aux_lem_242 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (u.U ξ)⁻¹.1 ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  X.mem_of_measurable_lem_2 P (fun F hF => (u.measurable_fld ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.fld_968 ξ β a]
    rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]

private def auxDef_5770 (ξ : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) : (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25ˣ := SubmoduleAlgHomNs3.auxDef_3030 (u.U ξ) (u.aux_mem_lem_628 P ξ) (u.aux_lem_242 P ξ)

private theorem aux_eq_zero_lem_223 (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) (h h' : B → ℕ) (β : B) (hh : h β + (c + 1) < h' β) :
    (X.aux_sym_5325 P D).π h' * ((u.auxDef_5770 P ε)⁻¹ * (u.auxDef_5770 P ξ)⁻¹ * u.auxDef_5770 P (ξ + ε)).1 * (X.aux_sym_5325 P D).π h = 0 := by
  have m := fun h => X.aux_sym_10782 P (AuxStruct92.measurable_lem_108 (p := p) D (AuxStruct92.aux_sym_5807 p P D h))
  have aux_sym_3 := mul_mem (u.aux_lem_242 P ε) (u.aux_lem_242 P ξ)
  have aux_sym_9701 := mul_mem aux_sym_3 (u.aux_mem_lem_628 P (ξ + ε))
  have eq : ((u.auxDef_5770 P ε)⁻¹ * (u.auxDef_5770 P ξ)⁻¹ * u.auxDef_5770 P (ξ + ε)).1 =
      SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) ((u.U ε)⁻¹.1 * (u.U ξ)⁻¹.1 * (u.U (ξ + ε)).1) := by
    rw [SubmoduleAlgHomNs3.aux_sym_10662 aux_sym_3 (u.aux_mem_lem_628 P _), SubmoduleAlgHomNs3.aux_sym_10662 (u.aux_lem_242 P ε) (u.aux_lem_242 P ξ)]
    rfl
  rw [eq, AuxStruct92.aux_eq_lem_3683, AuxStruct92.aux_eq_lem_3683, ← SubmoduleAlgHomNs3.aux_sym_10662 (m h') aux_sym_9701, ← SubmoduleAlgHomNs3.aux_sym_10662 (mul_mem (m h') aux_sym_9701) (m h),
    ← Units.val_mul, ← Units.val_mul, X.aux_eq_zero_lem_1165 (u.aux_sym_7843 ξ ε β) (by simp only [AuxStruct92.aux_sym_5807]; omega), SubmoduleAlgHomNs3.aux_sym_2933]
end AuxNs4275

theorem aux_lem_6461 {X : AuxStruct92 p Ω j κ} {D c : ℕ} (u : AuxNs4275 X D c) (P : aux_sym_5591) :
    ∃ w : AuxNs218 (X.aux_sym_5046 P) j (c + 1),
      (∀ H : Set (B → ℕ), w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1) := by
  obtain ⟨co, val, hom⟩ := X.aux_lem_2543 P u.poly (u.aux_mem_lem_628 P)
  obtain ⟨aux_sym_9011, val', hom'⟩ := X.aux_lem_2543 P u.fld_1833 (u.aux_lem_242 P)
  have zero : u.auxDef_5770 P 0 = 1 := Units.ext ((congrArg (fun v : Ω.toAuxStruct26.subalgebraDef_25ˣ => SubmoduleAlgHomNs3.aux_sym_47 _ v.1) u.zero).trans SubmoduleAlgHomNs3.aux_sym_324)
  exact ⟨⟨X.aux_sym_5325 P D, u.auxDef_5770 P, zero, co, aux_sym_9011, val, val', fun I h h' ne => ne.elim (hom I h h') (hom' I h h'),
    u.aux_eq_zero_lem_223 P⟩, X.aux_eq_lem_8023 P D, fun ξ S hS => SubmoduleAlgHomNs3.aux_eq_lem_15863 (u.aux_mem_lem_628 P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_lt_lem_779 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} {β : B} {h : ℕ} (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [AuxStruct92.aux_sym_242, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', aux_sym_5591.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_6042 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ aux_sym_8177 p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (aux_sym_8177 p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [aux_sym_8177, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
private theorem aux_le_lem_7572 (P : aux_sym_5591) {D s : ℕ} (hs : s ≤ p ^ D) {ω : AuxNs34 B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : AuxStruct92.aux_sym_242 (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - aux_sym_8177 p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ aux_sym_8177 p j D d β * (p : ℝ) ^ D := by
    simpa using aux_le_lem_6042 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : aux_sym_8177 p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : aux_sym_8177 p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [aux_sym_8177, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (aux_lt_lem_779 P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

namespace AuxNs2314
variable {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c s : ℕ} {w : AuxNs218 M j c} {η : ℝ} (g : AuxNs2314 w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem aux_eq_lem_192 : g.lift ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (L := g.N.Sub Unit) ((g.aux_sym_5371 ⊥).trans_eq (by rw [aux_eq_zero_lem_1398, mul_zero]))
end AuxNs2314

private theorem AuxStruct92.aux_le_lem_4024 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (S : Ω.Sub Unit) : aux_sym_6360 (X.aux_sym_79 P S) ≤ 1 := by
  have top : aux_sym_6360 (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.fld_1812, ← aux_eq_lem_4150, X.C.measurable_fld_7 _ .univ, X.law, probReal_univ]
  have h₁ : aux_sym_6360 (S ⊓ X.M P) ≤ aux_sym_6360 (⊤ : Ω.Sub Unit) := aux_sym_4351.monotone le_top
  have h₂ : 0 ≤ aux_sym_6360 (S ⊓ X.AuxNs187 P) := ENNReal.toReal_nonneg
  rw [SubmoduleAlgHomNs3.aux_lem_26527]
  linarith

private theorem sum_eq_of_finset_lem_20 (T : Finset B) (ω : AuxNs34 B) : aux_sym_378 (aux_sym_4076 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [aux_sym_378, aux_sym_4076, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Mod
variable {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D c s : ℕ} {η : ℝ} {w : AuxNs218 (X.aux_sym_5046 P) j (c + 1)} (g : AuxNs2314 w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.aux_sym_60 H = X.aux_sym_79 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurable_le_lem_3 (d : B → ℕ) :
    MeasurableSet (P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}) := by
  refine P.measurable_lem_13.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.measurable_lem_156).sub_const _).abs measurable_const

include hw
private theorem le_of_measurable_lem_13 {H : Set (B → ℕ)} {F : Set (AuxNs34 B)} (hF : MeasurableSet F)
    (h : AuxStruct92.aux_sym_347 p P D H ∩ P.aux_sym_7723 ⊆ F) : w.G.aux_sym_60 H ≤ X.aux_sym_79 P (X.C.cell F) :=
  (hw H).trans_le (X.le_of_measurable_lem_17 P (AuxStruct92.measurable_lem_100 P D H) hF h)

private theorem aux_sym_4615 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.aux_sym_60 {d} ≤ g.lift (X.aux_sym_79 P (X.C.cell (P.aux_sym_7723 ∩ {ω | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2}))) := by
  refine (g.aux_sym_6609 d).trans (g.mono (le_of_measurable_lem_13 hw (measurable_le_lem_3 d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => aux_le_lem_7572 P hs (e β) (hh β)⟩

private theorem aux_sym_10040 (hs : s ≤ p ^ D) (E : Set (AuxNs34 B)) (hE : MeasurableSet E) : g.lift (X.aux_sym_79 P (X.C.cell E)) ≤
    g.a.G.aux_sym_60 {d | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2} := by
  have cover : X.aux_sym_79 P (X.C.cell E) ≤ w.G.aux_sym_60 {h | ∃ ω ∈ E ∩ P.aux_sym_7723, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β} := by
    rw [hw]
    refine X.le_of_measurable_lem_17 P hE (AuxStruct92.measurable_lem_100 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := AuxStruct92.aux_mem_lem_1436 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (g.mono cover).trans ((g.aux_sym_4507 _).trans (g.a.G.aux_le_lem_365 ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => aux_le_lem_7572 P hs (e β) (hd β)⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) : aux_sym_8177 p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.aux_sym_7723 ∩ {ω : AuxNs34 B | ∀ β, |P.y ω β - aux_sym_8177 p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, aux_sym_3679⟩ => ?_
    have h₁ := (abs_le.1 (aux_sym_3679 β)).1
    have h₂ := (hω.1 β).1
    simp only [aux_sym_5591.y, aux_sym_4028] at h₁ h₂
    linarith [(hω.2 β).2]
  have := aux_sym_4615 g hw hs d
  rw [empty, X.C.aux_eq_lem_8136, AuxStruct92.aux_sym_79, aux_eq_lem_7548, g.aux_eq_lem_192, le_bot_iff, AuxNs3239.aux_sym_60, AuxNs3239.aux_eq_lem_14439,
    AuxNs6302.aux_iff_lem_1954] at this
  exact hd this

private theorem move (u : AuxNs4275 X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.aux_sym_79 P S).linearMapDef_4 (w.U ξ).1 = X.aux_sym_79 P (S.linearMapDef_4 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - aux_sym_8177 p j D d β)) :
    (g.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 g.a.T (aux_sym_9450.wittDef_21 p (aux_sym_7328 p) z)) ≤ g.lift (X.aux_sym_79 P (X.Y z (aux_sym_4076 T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (aux_sym_4076 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [aux_sym_4076], X.aux_sym_6181, ← X.C.fld_1812]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sum_eq_of_finset_lem_20] using ha)
    rw [this, AuxStruct92.aux_sym_79, aux_eq_lem_11935, g.lift_top]
    exact le_top
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hL : MeasurableSet {ω : AuxNs34 B | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω} :=
    measurableSet_le measurable_const (measurable_of_nnreal_lem_3 _ _)
  have cover : w.G.aux_sym_60 {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.aux_sym_79 P (X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (aux_sym_4076 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.aux_sym_2331 ∩ {ω | a + c / (p : ℝ) ^ D ≤ aux_sym_378 (aux_sym_4076 T) 0 ω}) := by
      rw [X.aux_sym_6181]
      exact (X.C.measurable_fld_2 _ _ hM hL).symm
    rw [cut]
    refine le_of_measurable_lem_13 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - aux_sym_8177 p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (aux_lt_lem_779 P D (e β))).2
      have h₂ := aux_le_lem_6042 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ aux_sym_8177 p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [aux_sym_5591.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sum_eq_of_finset_lem_20]
    linarith
  refine (g.move _ d).trans (g.mono ((AuxNs6302.aux_le_lem_3456 _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (auxDef_14174 _ Unit).mono ((AuxNs6302.aux_le_lem_3456 _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Mod

theorem eventually_filter_nonempty_lem_2 (X : AuxStruct92 p Ω j κ) {P : aux_sym_5591} (hP : P.AuxNs149 j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (AuxNs4275 X D c) → Nonempty (AuxNs462 X P D) := by
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.aux_sym_7269])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := aux_exists_lem_496 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D h_step_33768 h_step_36264 ⟨u⟩
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := aux_lem_6461 u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.aux_sym_79 P S)
    mono := g.mono.comp (auxDef_14174 (X.aux_le_lem_6520 P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, AuxStruct92.aux_sym_79, aux_eq_lem_16121 _ ((Sub.aux_eq_lem_16223 _).trans_le h)]
    fld_2696 S := congrArg g.lift (SubmoduleAlgHomNs3.aux_eq_lem_6125 _ S)
    lift_top := by rw [AuxStruct92.aux_sym_79, aux_eq_lem_11935, g.lift_top]
    fld_1967 S := (SubmoduleAlgHomNs3.aux_lem_26527 _ S).ge.trans (g.fld_1967 _)
    aux_sym_5371 S := by
      rw [← SubmoduleAlgHomNs3.aux_lem_26527 (X.aux_le_lem_6520 P)]
      refine (g.aux_sym_5371 _).trans ?_
      nlinarith [X.aux_le_lem_4024 P S]
    top := top g hw (h_step_33768.trans pow)
    aux_sym_4615 := aux_sym_4615 g hw (h_step_33768.trans pow)
    aux_sym_10040 := aux_sym_10040 g hw (h_step_33768.trans pow)
    move := move g hw u (h_step_36264.trans pow) hU }⟩

end aux_sym_4249.AuxNs4096.AuxNs5507
