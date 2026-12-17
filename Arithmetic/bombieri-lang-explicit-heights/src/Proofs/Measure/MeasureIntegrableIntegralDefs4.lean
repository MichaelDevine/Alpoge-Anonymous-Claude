module

public import Proofs.Measure.MeasureTendstoEventually7
public import Proofs.Measure.MeasureInnerProdTendstoLe
import Proofs.Measure.MeasureIntegrableTendsto

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

@[ext] structure AuxNs423 (L : Type*) [Lattice L] [AuxNs3889 L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ AuxNs3889.shift s pt
  aux_sym_4056 : IntegrableOn (fun r => AuxStruct315.rel pt (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0)
  aux_sym_2722 : IntegrableOn (fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r pt)) (Set.Ioi 0)
namespace AuxNs423
variable {L : Type*} [Lattice L] [AuxNs3889 L]
def aux_sym_3447 (F G : AuxNs423 L) (r : ℝ) : ℝ := AuxStruct315.rel F.pt (AuxNs3889.shift r G.pt)
def aux_sym_6416 (F G : AuxNs423 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (aux_sym_3447 F G r + aux_sym_3447 G F r))
theorem integrable_lem_98 : IntegrableOn
    (fun r => AuxStruct315.rel (AuxNs3889.base : L) (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (AuxStruct315.aux_sym_7315 (AuxNs3889.fld_2838 r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : AuxNs423 L := ⟨AuxNs3889.base, AuxNs3889.fld_2838, integrable_lem_98, integrable_lem_98⟩
def aux_sym_10069 (F : AuxNs423 L) : ℝ := val F.pt
end AuxNs423
namespace AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L]
theorem aux_lem_18303 (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem aux_eq_lem_9899 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, aux_lem_18303]
theorem aux_eq_lem_10226 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem aux_eq_lem_7064 (s : ℝ) (a b : L) : AuxStruct315.rel (shift s a) (shift s b) = AuxStruct315.rel a b := by
  simp only [AuxStruct315.rel, ← OrderIso.map_inf, aux_sym_5165]; ring
theorem aux_le_lem_7854 : 0 ≤ rank L := by
  have := AuxStruct315.aux_sym_5520 (fld_2838 (L := L) 1 zero_le_one)
  rw [aux_sym_5165] at this; linarith
end AuxNs3889
namespace AuxNs423
variable {L : Type*} [Lattice L] [AuxNs3889 L]
theorem aux_mono_lem_124 (F : AuxNs423 L) : Monotone fun s => AuxNs3889.shift s F.pt := fun s t h => by
  have := (AuxNs3889.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← AuxNs3889.shift_add, add_sub_cancel] at this
private theorem aux_lem_3168 (a : L) (G : AuxNs423 L) : Antitone fun r => AuxStruct315.rel a (AuxNs3889.shift r G.pt) :=
  fun _ _ h => AuxStruct315.aux_le_lem_9646 a (G.aux_mono_lem_124 h)
theorem integrable_lem_89 (s : ℝ) (F : AuxNs423 L) :
    IntegrableOn (fun r => AuxStruct315.rel (AuxNs3889.shift s F.pt) (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r (AuxNs3889.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrable_lem_66 (aux_lem_3168 F.pt o) F.aux_sym_4056 (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (AuxNs3889.aux_eq_lem_7064 s _ _).symm.trans ?_
    rw [← AuxNs3889.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← AuxNs3889.shift_add] using integrable_lem_66 (aux_lem_3168 _ F) F.aux_sym_2722 s
def shift (s : ℝ) (F : AuxNs423 L) : AuxNs423 L where
  pt := AuxNs3889.shift s F.pt
  chain t ht := by rw [AuxNs3889.aux_eq_lem_10226]; exact (AuxNs3889.shift s).monotone (F.chain t ht)
  aux_sym_4056 := (integrable_lem_89 s F).1
  aux_sym_2722 := (integrable_lem_89 s F).2
@[simp] theorem aux_eq_lem_8339 (s : ℝ) (F : AuxNs423 L) : (F.shift s).pt = AuxNs3889.shift s F.pt := rfl
@[simp] theorem aux_eq_lem_10070 : (o : AuxNs423 L).pt = AuxNs3889.base := rfl
theorem aux_eq_lem_10937 (s : ℝ) (F : AuxNs423 L) : (F.shift s).aux_sym_10069 = F.aux_sym_10069 + s * AuxNs3889.rank L := AuxNs3889.aux_sym_5165 s F.pt
theorem integrable_lem_84 {F G : AuxNs423 L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => AuxStruct315.rel a (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r a) = AuxStruct315.rel (AuxNs3889.shift (-r) o.pt) a :=
    fun r => by rw [← AuxNs3889.aux_eq_lem_7064 (-r), AuxNs3889.aux_eq_lem_9899, aux_eq_lem_10070]
  have anti : Antitone fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r a) := fun r r' h => by
    simpa only [back] using AuxStruct315.aux_le_lem_5168 (o.aux_mono_lem_124 (neg_le_neg h)) a
  exact ⟨G.aux_sym_4056.mono_nonneg (aux_lem_3168 a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => AuxStruct315.aux_le_lem_9282 _ _) (.of_forall fun _ => AuxStruct315.aux_le_lem_5168 h₂ _),
    F.aux_sym_2722.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => AuxStruct315.aux_le_lem_9282 _ _)
      (.of_forall fun r => AuxStruct315.aux_le_lem_9646 _ ((AuxNs3889.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [AuxNs3889 L']
def auxDef_64 (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (aux_sym_6589 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (AuxNs3889.shift s a) = AuxNs3889.shift s (f a)) (hb : f AuxNs3889.base = AuxNs3889.base)
    (F : AuxNs423 L) : AuxNs423 L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  aux_sym_4056 := by simpa only [← hb, ← hs, AuxStruct315.rel, ← hi, aux_sym_6589] using F.aux_sym_4056
  aux_sym_2722 := by simpa only [← hb, ← hs, AuxStruct315.rel, ← hi, aux_sym_6589] using F.aux_sym_2722
end AuxNs423

end aux_sym_4249
