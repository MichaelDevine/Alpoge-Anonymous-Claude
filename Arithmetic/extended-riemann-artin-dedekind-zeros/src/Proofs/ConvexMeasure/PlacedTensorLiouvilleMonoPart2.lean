module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureTypeclass
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsCombinatoricsGraphStruct16Part2
import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsSwapCombinatoricsGraph134Part2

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
  ⟨fun ω => (IsTensorLiouvilleLtPred I).refl' ω, fun _ _ e => e⟩
theorem ConvexMeasureNs1526.mul {g h : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : ConvexMeasureNs1526 g) (hh : ConvexMeasureNs1526 h) :
    ConvexMeasureNs1526 (g * h) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hh
  exact ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (matrix_eq_zero_lem_168.mono Finset.subset_union_right)⟩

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
  Finite.of_injective (fun g : convexMeasureDef_252 I => CombinatoricsGraphSwapNs.bijDef_8 (g.2 : Renaming g.1 I))
    fun a b h => Subtype.ext (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_4170 a.2 b.2 (congrArg DFunLike.coe h))
theorem SchemesCurvesNs400.convex_measure_le_lem_2748 (s : Finset (SchemesCurvesNs400 N)) : Finite (Subgroup.closure (s : Set (SchemesCurvesNs400 N))) := by
  choose J matrix_eq_zero_lem_168 using fun g : SchemesCurvesNs400 N => (g.2 : ∃ I : Finset N, Renaming g.1 I)
  let H : Subgroup (SchemesCurvesNs400 N) := (convexMeasureDef_252 (s.biUnion J)).comap (SchemesCurvesNs400 N).subtype
  have hle : Subgroup.closure (s : Set (SchemesCurvesNs400 N)) ≤ H :=
    (Subgroup.closure_le H).2 fun g hg => (matrix_eq_zero_lem_168 g).mono (Finset.subset_biUnion_of_mem J hg)
  have : Finite H := @Finite.of_injective _ _ (convex_measure_eq_lem_6522 _) (fun g : H => (⟨g.1.1, g.2⟩ : convexMeasureDef_252 (s.biUnion J)))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : convexMeasureDef_252 (s.biUnion J) => x.1) h))
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
theorem combinatorics_graph_eq_of_disjoint_lem_38 (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_212 e, fun ω n => congrFun (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5356 e ω) n⟩

theorem ConvexMeasureNs106.ideal_eq_lem_112 (Y : ConvexMeasureNs106 N) : Y.move 1 = Y := Setoid.ext fun _ _ => Iff.rfl
theorem ConvexMeasureNs106.move_mul (g h : Equiv.Perm (ConvexMeasureStruct2 N)) (Y : ConvexMeasureNs106 N) : Y.move (g * h) = (Y.move h).move g :=
  Setoid.ext fun _ _ => Iff.rfl
theorem ConvexMeasureNs106.convex_measure_eq_lem_182 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y Y' : ConvexMeasureNs106 N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g :=
  (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_inf Y Y'
theorem ConvexMeasureNs106.convex_measure_iff_lem_254 (g : Equiv.Perm (ConvexMeasureStruct2 N)) (Y Y' : ConvexMeasureNs106 N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).map_sup Y Y'
theorem ConvexMeasureNs106.convex_measure_iff_lem_210 (g : Equiv.Perm (ConvexMeasureStruct2 N)) {Y Y' : ConvexMeasureNs106 N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (CombinatoricsGraphNs422.combinatoricsGraphDef_462 g).le_iff_le
theorem Renaming.convex_measure_eq_lem_6970 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (h : Renaming g I) :
    (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 I ∧ (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred I :=
  ⟨CombinatoricsGraphNs422.combinatorics_graph_eq_lem_2132 h (CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 h), CombinatoricsGraphNs422.combinatorics_graph_eq_lem_4592 (CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 h)⟩
theorem Renaming.convex_measure_eq_of_disjoint_lem_18 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I') : Y.move g = Y := by
  have k : ∀ a, Y (g.symm a) a := fun a => hY (CombinatoricsGraphSwapNs.combinatorics_graph_le_of_disjoint_lem_6 hd ((CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 h).1 a))
  exact Setoid.ext fun a b => ⟨fun e => Y.trans (Y.symm (k a)) (Y.trans e (k b)),
    fun e => Y.trans (k a) (Y.trans e (Y.symm (k b)))⟩
theorem Renaming.combinatorics_graph_eq_lem_2218 {g : Equiv.Perm (ConvexMeasureStruct2 N)} {I : Finset N} (h : Renaming g I) {Y : ConvexMeasureNs106 N}
    (hY : Y.ArtinGaloisNs2186 I) : (Y.move g).ArtinGaloisNs2186 I ∧ artinGaloisDef_934 I (Y.move g) = artinGaloisDef_934 I Y :=
  ⟨fun a b e => hY ((CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 h).2 a b e), CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2218 h hY⟩
theorem ConvexMeasureNs406.ideal_eq_lem_112 (x : ConvexMeasureNs406 N) : x.move 1 = x := funext fun t => ConvexMeasureNs106.ideal_eq_lem_112 (x t)
theorem ConvexMeasureNs406.move_mul (g h : Equiv.Perm (ConvexMeasureStruct2 N)) (x : ConvexMeasureNs406 N) : x.move (g * h) = (x.move h).move g :=
  funext fun t => ConvexMeasureNs106.move_mul g h (x t)

open Classical in
def IsCardExistsPred84 {α : Type} (I : Finset N) (f : ConvexMeasureStruct2 N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) => f (extend_2 I b) = a).card
theorem convex_measure_eq_lem_6604 {α : Type} (I : Finset N) (f f' : ConvexMeasureStruct2 N → α) (hf : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker f) I)
    (hf' : ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker f') I) (h : ∀ a, IsCardExistsPred84 I f a = IsCardExistsPred84 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  unfold IsCardExistsPred84 at h
  obtain ⟨e, he⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_eq_of_card_lem_10 (fun b => f (extend_2 I b)) (fun b => f' (extend_2 I b))
    fun a => by convert h a
  refine ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_212 e, fun ω => ?_⟩
  have h₁ : coreArithmeticDef_826 I (CombinatoricsGraphSwapNs.combinatoricsGraphDef_566 I e ω) (extend_2 I (e (CombinatoricsGraphSwapNs.core_arithmetic_prop_of_inj_lem I ω))) :=
    CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_80.2 (by rw [CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5356, CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_4112])
  exact (hf' h₁).trans ((he _).trans (hf (CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_3164 ω)))
theorem convex_measure_eq_lem_6346 (σ : Equiv.Perm N) (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 (I.image σ) ∧ (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred (I.image σ) :=
  ⟨CombinatoricsGraphSwapNs.combinatoricsGraphDef_408 σ hσ, CombinatoricsGraphSwapNs.combinatorics_graph_mem_lem_152 hσ hS, CombinatoricsGraphSwapNs.combinatorics_graph_iff_lem_400 hσ,
    fun I => ⟨CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_5960 hσ I, CombinatoricsGraphSwapNs.combinatorics_graph_eq_lem_2784 hσ I⟩⟩
end General

theorem convex_measure_prop_lem_1454 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) {g h : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans (hg (h.1 ω)) (hh ω)
theorem witt_subspace_prop_of_witt_lem_92 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) {g : SchemesCurvesNs400 CombinatoricsGraphNs16} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  have k := hg (g.1.symm ω)
  rw [Equiv.apply_symm_apply] at k
  exact Z.symm k
def artin_galois_exists_of_submodule_lem (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => convex_measure_prop_lem_1454 Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => witt_subspace_prop_of_witt_lem_92 Z hg

theorem disjoint_eq_lem_2 (J A : Finset CombinatoricsGraphNs16) : ∃ σ : Equiv.Perm CombinatoricsGraphNs16, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := CombinatoricsGraphSwapNs.disjoint_eq_lem_2 J A

def CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 (c : ℕ) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16 := (n.1, Nat.pair c n.2)
theorem CombinatoricsGraphNs16.matrix_linear_iff_lem_848 {c c' : ℕ} {n n' : CombinatoricsGraphNs16} (h : CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n = CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c' n') : c = c' ∧ n = n' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨(Nat.pair_eq_pair.1 h₂).1, Prod.ext h₁ (Nat.pair_eq_pair.1 h₂).2⟩
def CombinatoricsGraphNs16.tensor_liouville_le_lem_2 (c : ℕ) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : ConvexMeasureStruct2 CombinatoricsGraphNs16 := fun n => ω (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n)
def CombinatoricsGraphNs16.IsConvexMeasureNePred (c : ℕ) : ConvexMeasureNs106 CombinatoricsGraphNs16 := Setoid.ker fun (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) (n : {n // ∀ m, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c m ≠ n}) => ω n
def ConvexMeasureNs406.IsSumEqPred (c : ℕ) (x : ConvexMeasureNs406 CombinatoricsGraphNs16) : ConvexMeasureNs406 CombinatoricsGraphNs16 := fun t =>
  if t ≤ 0 then Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (x t) ⊓ CombinatoricsGraphNs16.IsConvexMeasureNePred c else Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (x t)

private theorem convex_measure_eq_lem_906 (c : ℕ) (I : Finset CombinatoricsGraphNs16) :
    Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (IsTensorLiouvilleLtPred I) ⊓ CombinatoricsGraphNs16.IsConvexMeasureNePred c = IsTensorLiouvilleLtPred (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  ext a b
  refine ⟨fun ⟨h₁, h₂⟩ => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun m hm => ?_, fun h => ⟨CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.2 fun n hn => ?_, ?_⟩⟩
  · rcases em (∃ n, CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c n = m) with ⟨n, rfl⟩ | hc
    · exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h₁ n fun hn => hm (Finset.mem_image_of_mem _ hn)
    · exact congrFun h₂ ⟨m, fun n e => hc ⟨n, e⟩⟩
  · refine CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h _ fun hm => ?_
    obtain ⟨_, hn', e⟩ := Finset.mem_image.1 hm
    exact hn ((CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2 ▸ hn')
  · exact funext fun m => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 h m.1 fun hm => by
      obtain ⟨n, -, e⟩ := Finset.mem_image.1 hm
      exact m.2 n e

theorem convex_measure_eq_lem_6410 (c : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ g : SchemesCurvesNs400 CombinatoricsGraphNs16,
    (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) ∧ (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) ∧
      ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → x.IsSumEqPred c = x.move g.1 := by
  obtain ⟨σ, S, h_step_hyp_15786, h_step_hyp_6148, h_log_height_hyp_40⟩ := CombinatoricsGraphSwapNs.combinatorics_graph_exists_lem_80 I (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)
    (fun a _ b _ e => (CombinatoricsGraphNs16.matrix_linear_iff_lem_848 e).2) fun _ _ => rfl
  have hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [h_step_hyp_15786]
  obtain ⟨g, hg, h_step_hyp_31686, h_exists_hyp_126⟩ := convex_measure_eq_lem_6346 σ hσ S h_log_height_hyp_40
  have core_arithmetic_eq_of_has_deriv_lem : I.image σ = I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c) := Finset.image_congr fun n hn => h_step_hyp_6148 n hn
  obtain ⟨h_step_hyp_23306, hoff⟩ := h_exists_hyp_126 I
  rw [core_arithmetic_eq_of_has_deriv_lem] at h_step_hyp_23306 hoff
  have key : ∀ a, coreArithmeticDef_826 I (g.symm a) (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c a) := fun a => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 fun n hn => Fin.ext <| by
    have k := h_step_hyp_31686 (g.symm a) n
    rw [Equiv.apply_symm_apply, h_step_hyp_6148 n hn] at k
    exact k.symm
  have h_step_hyp_63234 : ∀ R : ConvexMeasureNs106 CombinatoricsGraphNs16, R.ArtinGaloisNs2186 I → Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) R = R.move g := fun R hR =>
    Setoid.ext fun a b => (CombinatoricsGraphSwapNs.convex_measure_iff_lem_140 hR (key a) (key b)).symm
  refine ⟨⟨g, S, hg⟩, h_step_hyp_23306, hoff, fun x hx => funext fun t => ?_⟩
  show (if t ≤ 0 then _ else _) = ConvexMeasureNs106.move g (x t)
  split_ifs with ht
  · have hR : (x.core_arithmetic_eq_lem_110 I t).ArtinGaloisNs2186 I := show coreArithmeticDef_826 I ≤ x t ⊔ coreArithmeticDef_826 I from le_sup_right
    have hc : ∀ A B : ConvexMeasureNs106 CombinatoricsGraphNs16, Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) (A ⊓ B) =
        Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) A ⊓ Setoid.comap (CombinatoricsGraphNs16.tensor_liouville_le_lem_2 c) B := fun _ _ => Setoid.ext fun _ _ => Iff.rfl
    rw [hx.neg t ht, ConvexMeasureNs106.convex_measure_eq_lem_182, hoff, hc, inf_assoc, convex_measure_eq_lem_906, h_step_hyp_63234 _ hR]
  · exact h_step_hyp_63234 _ (hx.pos t (lt_of_not_ge ht))
end PlacedTensorLiouville
