module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrable14Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

@[ext] structure Chain2 (L : Type*) [Lattice L] [ConvexMeasureNs1242 L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ConvexMeasureNs1242.shift s pt
  integrable_eq_fld_4 : IntegrableOn (fun r => ConvexMeasureNs2062.rel pt (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base)) (Set.Ioi 0)
  integrable_eq_fld_2 : IntegrableOn (fun r => ConvexMeasureNs2062.rel ConvexMeasureNs1242.base (ConvexMeasureNs1242.shift r pt)) (Set.Ioi 0)
namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
def coeffAbsSumDef (F G : Chain2 L) (r : ℝ) : ℝ := ConvexMeasureNs2062.rel F.pt (ConvexMeasureNs1242.shift r G.pt)
def integrableIntegralDef (F G : Chain2 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r))
theorem integrable_eq_lem_240 : IntegrableOn
    (fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.base : L) (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base)) (Set.Ioi 0) := by
  exact integrableOn_zero.congr_fun
    (fun r hr => (ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (ConvexMeasureNs1242.prop_fld_2278 r (le_of_lt hr))).symm) measurableSet_Ioi
def o : Chain2 L := ⟨ConvexMeasureNs1242.base, ConvexMeasureNs1242.prop_fld_2278, integrable_eq_lem_240, integrable_eq_lem_240⟩
def convex_measure_eq_lem_7024 (F : Chain2 L) : ℝ := val F.pt
end Chain2
namespace ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
theorem convex_measure_eq_lem_4136 (a : L) : shift 0 a = a :=
  (shift 0).injective (by rw [← shift_add, add_zero])
theorem convex_measure_eq_lem_4456 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by
  rw [← shift_add, neg_add_cancel, convex_measure_eq_lem_4136]
theorem convex_measure_eq_lem_4574 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem convex_measure_le_lem_1800 (s : ℝ) (a b : L) : ConvexMeasureNs2062.rel (shift s a) (shift s b) = ConvexMeasureNs2062.rel a b := by
  simp only [ConvexMeasureNs2062.rel, ← OrderIso.map_inf, polynomial_rings_lt_lem_128, add_sub_add_right_eq_sub]
theorem convex_measure_le_lem_3202 : 0 ≤ rank L := by
  simpa [polynomial_rings_lt_lem_128] using ConvexMeasureNs2062.convex_measure_le_lem_2072 (prop_fld_2278 (L := L) 1 zero_le_one)
private theorem mono_eq_lem_46 {a : L} (h : ∀ s, 0 ≤ s → a ≤ shift s a) :
    Monotone fun s => shift s a := fun s t hst => by
  simpa [← shift_add] using (shift s).monotone (h (t - s) (sub_nonneg.2 hst))
private theorem convex_measure_eq_lem_2538 (s : ℝ) (a b : L) :
    ConvexMeasureNs2062.rel (shift s a) b = ConvexMeasureNs2062.rel a (shift (-s) b) := by
  rw [← convex_measure_le_lem_1800 s a, ← shift_add, add_neg_cancel, convex_measure_eq_lem_4136]
end ConvexMeasureNs1242
namespace Chain2
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]
theorem mono_eq_lem_100 (F : Chain2 L) : Monotone fun s => ConvexMeasureNs1242.shift s F.pt :=
  ConvexMeasureNs1242.mono_eq_lem_46 F.chain
private theorem convex_measure_eq_lem_2112 (a : L) {b : L} (hb : ∀ s, 0 ≤ s → b ≤ ConvexMeasureNs1242.shift s b) :
    Antitone fun r => ConvexMeasureNs2062.rel a (ConvexMeasureNs1242.shift r b) :=
  fun _ _ h => ConvexMeasureNs2062.convex_measure_le_lem_3936 a (ConvexMeasureNs1242.mono_eq_lem_46 hb h)
private theorem convex_measure_eq_lem_4102 (a : L) :
    Antitone fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.base : L) (ConvexMeasureNs1242.shift r a) := fun r r' h => by
  simpa [ConvexMeasureNs1242.convex_measure_eq_lem_2538] using
    ConvexMeasureNs2062.convex_measure_le_lem_2076 (ConvexMeasureNs1242.mono_eq_lem_46 ConvexMeasureNs1242.prop_fld_2278 (neg_le_neg h)) a
theorem integrable_eq_lem_214 (s : ℝ) (F : Chain2 L) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel (ConvexMeasureNs1242.shift s F.pt) (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base))
      (Set.Ioi 0) ∧
    IntegrableOn (fun r => ConvexMeasureNs2062.rel ConvexMeasureNs1242.base (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift s F.pt)))
      (Set.Ioi 0) := by
  refine ⟨?_, by simpa only [← ConvexMeasureNs1242.shift_add] using
    integrable_eq_lem_164       (convex_measure_eq_lem_4102 F.pt) F.integrable_eq_fld_2 s⟩
  simpa only [ConvexMeasureNs1242.convex_measure_eq_lem_2538, ← ConvexMeasureNs1242.shift_add, add_comm] using
    integrable_eq_lem_164 (convex_measure_eq_lem_2112 F.pt ConvexMeasureNs1242.prop_fld_2278) F.integrable_eq_fld_4 (-s)
def shift (s : ℝ) (F : Chain2 L) : Chain2 L where
  pt := ConvexMeasureNs1242.shift s F.pt
  chain t ht := ConvexMeasureNs1242.convex_measure_eq_lem_4574 s t F.pt ▸ (ConvexMeasureNs1242.shift s).monotone (F.chain t ht)
  integrable_eq_fld_4 := (integrable_eq_lem_214 s F).1
  integrable_eq_fld_2 := (integrable_eq_lem_214 s F).2
@[simp] theorem convex_measure_mem_lem_274 (s : ℝ) (F : Chain2 L) : (F.shift s).pt = ConvexMeasureNs1242.shift s F.pt := rfl
@[simp] theorem convex_measure_eq_lem_4516 : (o : Chain2 L).pt = ConvexMeasureNs1242.base := rfl
theorem card_abs_eq_lem_18 (s : ℝ) (F : Chain2 L) : (F.shift s).convex_measure_eq_lem_7024 = F.convex_measure_eq_lem_7024 + s * ConvexMeasureNs1242.rank L :=
  ConvexMeasureNs1242.polynomial_rings_lt_lem_128 s F.pt
theorem integrable_eq_lem_204 {F G : Chain2 L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => ConvexMeasureNs2062.rel a (ConvexMeasureNs1242.shift r ConvexMeasureNs1242.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => ConvexMeasureNs2062.rel ConvexMeasureNs1242.base (ConvexMeasureNs1242.shift r a)) (Set.Ioi 0) :=
  ⟨Integrable.mono' G.integrable_eq_fld_4 (convex_measure_eq_lem_2112 a ConvexMeasureNs1242.prop_fld_2278).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => by
        simpa [abs_of_nonneg, ConvexMeasureNs2062.convex_measure_le_lem_3808] using ConvexMeasureNs2062.convex_measure_le_lem_2076 h₂ _),
    Integrable.mono' F.integrable_eq_fld_2 (convex_measure_eq_lem_4102 a).measurable.aestronglyMeasurable
      (ae_of_all _ fun r => by
        simpa [abs_of_nonneg, ConvexMeasureNs2062.convex_measure_le_lem_3808] using
          ConvexMeasureNs2062.convex_measure_le_lem_3936 _ ((ConvexMeasureNs1242.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ConvexMeasureNs1242 L']
def convexMeasureDef_6 (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ConvexMeasureNs1242.shift s a) = ConvexMeasureNs1242.shift s (f a))
    (hb : f ConvexMeasureNs1242.base = ConvexMeasureNs1242.base)
    (F : Chain2 L) : Chain2 L' where
  pt := f F.pt
  chain s h := hs s F.pt ▸ inf_eq_left.1 (by rw [← hi, inf_eq_left.2 (F.chain s h)])
  integrable_eq_fld_4 := by simpa only [← hb, ← hs, ConvexMeasureNs2062.rel, ← hi, core_arithmetic_eq_lem_15176] using F.integrable_eq_fld_4
  integrable_eq_fld_2 := by simpa only [← hb, ← hs, ConvexMeasureNs2062.rel, ← hi, core_arithmetic_eq_lem_15176] using F.integrable_eq_fld_2
end Chain2

end PlacedTensorLiouville
