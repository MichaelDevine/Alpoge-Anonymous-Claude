module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsCombinatoricsGraphStruct16
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section General
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 h le
theorem Renaming.mul {g h : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (IsTensorLiouvilleLtPred I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.core_arithmetic_eq_lem_90 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 hg
theorem Renaming.mvpoly_poly_eq_lem (I : Finset N) : Renaming (1 : Equiv.Perm (ConvexMeasureStruct2 N)) I :=
  ⟨fun _ => (IsTensorLiouvilleLtPred I).refl' _, fun _ _ h => h⟩
theorem ConvexMeasureNs1526.mul {g h : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) (hh : ConvexMeasureNs1526 h) :
    ConvexMeasureNs1526 (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, matrix_eq_zero_lem_168⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (matrix_eq_zero_lem_168.mono Finset.subset_union_right)⟩

def convexMeasureDef_252 (I : Finset N) : Subgroup (Equiv.Perm (ConvexMeasureStruct2 N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.mvpoly_poly_eq_lem I
  inv_mem' := Renaming.core_arithmetic_eq_lem_90

def SchemesCurvesNs400 (N : Type) [ConvexMeasureTypeclass N] [DecidableEq N] : Subgroup (Equiv.Perm (ConvexMeasureStruct2 N)) where
  carrier := {g | ConvexMeasureNs1526 g}
  mul_mem' := ConvexMeasureNs1526.mul
  one_mem' := ⟨∅, Renaming.mvpoly_poly_eq_lem ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.core_arithmetic_eq_lem_90⟩

theorem convex_measure_eq_lem_6522 (I : Finset N) : Finite (convexMeasureDef_252 I) :=
  Finite.of_injective (fun g : convexMeasureDef_252 I => CombinatoricsGraphSwapNs.polynomial_rings_prop_of_val_lem I g.1) fun g g' e =>
    Subtype.ext (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_4170 g.2 g'.2 e)
theorem SchemesCurvesNs400.convex_measure_le_lem_2748 (s : Finset (SchemesCurvesNs400 N)) : Finite (Subgroup.closure (s : Set (SchemesCurvesNs400 N))) := by
  choose I hI using fun g : SchemesCurvesNs400 N => (g.2 : ConvexMeasureNs1526 g.1)
  have le : Subgroup.closure (s : Set (SchemesCurvesNs400 N)) ≤ (convexMeasureDef_252 (s.sup I)).subgroupOf (SchemesCurvesNs400 N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := convex_measure_eq_lem_6522 (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (SchemesCurvesNs400 N)) => (⟨g.1.1, le g.2⟩ : convexMeasureDef_252 (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem combinatorics_graph_eq_of_disjoint_lem_38 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_212 e, fun ω n => congrFun (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5356 e ω) n⟩

theorem ConvexMeasureNs106.ideal_eq_lem_112 (Y : ConvexMeasureNs106 N) : Y.move 1 = Y := rfl
theorem ConvexMeasureNs106.move_mul (g h : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem ConvexMeasureNs106.convex_measure_eq_lem_182 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y Y' : ConvexMeasureNs106 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem ConvexMeasureNs106.convex_measure_iff_lem_254 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y Y' : ConvexMeasureNs106 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_sup Y Y'
theorem ConvexMeasureNs106.convex_measure_iff_lem_210 (g : Equiv.Perm (ConvexMeasureStruct2 N)) {Y Y' : ConvexMeasureNs106 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).le_iff_le
theorem Renaming.convex_measure_eq_lem_6970 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (h : Renaming g I) :
    (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I ∧ (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I :=
  ⟨CombinatoricsGraphNs422.combinatorics_graph_eq_lem_2132 h h.core_arithmetic_eq_lem_90, CombinatoricsGraphNs422.combinatorics_graph_eq_lem_4592 h.core_arithmetic_eq_lem_90⟩
theorem Renaming.convex_measure_eq_of_disjoint_lem_18 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I') : Y.move g = Y := by
  ext a b
  exact CombinatoricsGraphSwapNs.convex_measure_iff_lem_140 hY (CombinatoricsGraphSwapNs.combinatorics_graph_le_of_disjoint_lem_6 hd (h.core_arithmetic_eq_lem_90.1 a)) (CombinatoricsGraphSwapNs.combinatorics_graph_le_of_disjoint_lem_6 hd (h.core_arithmetic_eq_lem_90.1 b))
theorem Renaming.combinatorics_graph_eq_lem_2218 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (h : Renaming g I) {Y : ConvexMeasureNs106 N}
    (hY : Y.ArtinGaloisNs2186 I) : (Y.move g).ArtinGaloisNs2186 I ∧ artinGaloisDef_934 I (Y.move g) = artinGaloisDef_934 I Y :=
  ⟨h.convex_measure_eq_lem_6970.1.ge.trans ((ConvexMeasureNs106.convex_measure_iff_lem_210 g).2 hY), CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2218 h hY⟩
theorem ConvexMeasureNs406.ideal_eq_lem_112 (x : ConvexMeasureNs406 N) : x.move 1 = x := rfl
theorem ConvexMeasureNs406.move_mul (g h : Equiv.Perm (ConvexMeasureStruct2 N)) (x : ConvexMeasureNs406 N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def IsCardExistsPred84 {α : Type} (I : Finset N) (f : ConvexMeasureStruct2 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) => f (extend_2 I b) = a).card
theorem convex_measure_eq_lem_6604 {α : Type} (I : Finset N) (f f' : ConvexMeasureStruct2 N → α) (hf : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker f) I)
    (hf' : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker f') I) (h : ∀ a, IsCardExistsPred84 I f a = IsCardExistsPred84 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_eq_of_card_lem_10 (fun b => f (extend_2 I b)) (fun b => f' (extend_2 I b)) h
  refine ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_212 e, fun ω => ?_⟩
  have h₁ : f' (extend_2 I (CombinatoricsGraphSwapNs.core_arithmetic_prop_of_inj_lem I (CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e ω))) = f' (CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e ω) :=
    hf' (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_3164 _)
  have h₂ : f (extend_2 I (CombinatoricsGraphSwapNs.core_arithmetic_prop_of_inj_lem I ω)) = f ω := hf (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_3164 _)
  rw [← h₁, CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5356, he, h₂]
theorem convex_measure_eq_lem_6346 (σ : Equiv.Perm N) (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 (I.image σ) ∧ (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred (I.image σ) :=
  ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hσ, CombinatoricsGraphSwapNs.combinatorics_graph_mem_lem_152 hσ hS, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_400 hσ,
    fun I => ⟨CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5960 hσ I, CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2784 hσ I⟩⟩
end General

theorem convex_measure_prop_lem_1454 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) {g h : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem witt_subspace_prop_of_witt_lem_92 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def artin_galois_exists_of_submodule_lem (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => convex_measure_prop_lem_1454 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => witt_subspace_prop_of_witt_lem_92 Z hg

theorem disjoint_eq_lem_2 (J A : Finset CombinatoricsGraphNs16) : ∃ σ : Equiv.Perm CombinatoricsGraphNs16, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := CombinatoricsGraphSwapNs.disjoint_eq_lem_2 J A

def CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c : ℕ) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16 := (n.1, Nat.pair c n.2)
theorem CombinatoricsGraphNs16.matrix_linear_iff_lem_848 {c c' : ℕ} {n n' : CombinatoricsGraphNs16} (h : CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def CombinatoricsGraphNs16.tensor_liouville_le_lem_2 (c : ℕ) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => ω (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n)
def CombinatoricsGraphNs16.IsConvexMeasureNePred (c : ℕ) : ConvexMeasureNs106 CombinatoricsGraphNs16 := Setoid.ker fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : {n // ∀ m, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c m ≠ n}) => ω n
def ConvexMeasureNs406.IsSumEqPred (c : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 := fun t =>
  if t ≤ 0 then Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (x t) ⊓ CombinatoricsGraphNs16.IsConvexMeasureNePred c else Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (x t)
private theorem convex_measure_eq_lem_906 (c : ℕ) (I : Finset CombinatoricsGraphNs16) :
    Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (IsTensorLiouvilleLtPred I) ⊓ CombinatoricsGraphNs16.IsConvexMeasureNePred c = IsTensorLiouvilleLtPred (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_
    by_cases copy : ∃ m, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun m hm => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c m) fun mem => ?_,
      funext fun n => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem convex_measure_eq_lem_6410 (c : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ g : SchemesCurvesNs400 CombinatoricsGraphNs16,
    (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) ∧ (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) ∧
      ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → x.IsSumEqPred c = x.move g.1 := by
  obtain ⟨σ, S, keep, h_step_hyp_63234, fix⟩ :=
    CombinatoricsGraphSwapNs.combinatorics_graph_exists_lem_80 I (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) (fun _ _ _ _ e => (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2) fun _ _ => rfl
  obtain ⟨g, hg, IsCardAbsSumLePred2, core_arithmetic_exists_lem_1016⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) := Finset.image_congr h_step_hyp_63234
  have agree (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : coreArithmeticDef_826 I (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c ω) (g.symm ω) :=
    CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => Fin.ext <| by
      rw [← IsCardAbsSumLePred2 (g.symm ω) n, g.apply_symm_apply]
      exact CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_1748 ω (h_step_hyp_63234 n hn).symm
  have comap_eq {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} (hY : Y.ArtinGaloisNs2186 I) : Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) Y = Y.move g := by
    ext a b
    exact CombinatoricsGraphSwapNs.convex_measure_iff_lem_140 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (core_arithmetic_exists_lem_1016 I).1, image ▸ (core_arithmetic_exists_lem_1016 I).2, fun x hx => funext fun t => ?_⟩
  change ConvexMeasureNs406.IsSumEqPred c x t = ConvexMeasureNs106.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [ConvexMeasureNs406.IsSumEqPred, ite_eq_left ht, hx.neg t ht, ConvexMeasureNs106.convex_measure_eq_lem_182, (core_arithmetic_exists_lem_1016 I).2, image, ← convex_measure_eq_lem_906,
      ← comap_eq (Y := x.core_arithmetic_eq_lem_110 I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [ConvexMeasureNs406.IsSumEqPred, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end PlacedTensorLiouville
