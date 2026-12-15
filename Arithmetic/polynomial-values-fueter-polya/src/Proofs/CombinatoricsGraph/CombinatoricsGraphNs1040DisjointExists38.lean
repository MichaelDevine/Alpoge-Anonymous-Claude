module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEq
import Proofs.CombinatoricsGraph.ComplexAnalyticNs196ConvexMeasureEq
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs1040

theorem disjoint_exists_lem_38 (I : Finset CombinatoricsGraphNs16) : ∃ (I' : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400 CombinatoricsGraphNs16), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (coreArithmeticDef_826 I).move g.1 = coreArithmeticDef_826 I' ∧ (IsTensorLiouvilleLtPred I).move g.1 = IsTensorLiouvilleLtPred I' := by
  obtain ⟨σ, size, -, core_arithmetic_eq_lem_5888, fix⟩ := disjoint_eq_lem_2 I ∅
  obtain ⟨g, hg, -, move⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, core_arithmetic_eq_lem_5888.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I : Finset N}

private theorem combinatorics_graph_eq_lem_4750 {g : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (p : ConvexMeasureStruct2 N → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun a => p (g (extend_2 I a))) = ComplexAnalyticNs196.card_abs_prod_le_lem fun a => p (extend_2 I a) := by
  classical
  let e : ((n : I) → Fin (ConvexMeasureTypeclass.size (n : N))) → (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) :=
    fun a n => g (extend_2 I a) n
  have comm : ∀ a, extend_2 I (e a) = g (extend_2 I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [extend_2, hn, e]
    · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.1 _) n hn]
      simp [extend_2, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extend_2] using this
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem combinatorics_graph_eq_lem_2090 {α β : Type} (f : ConvexMeasureStruct2 N → α) (f' : ConvexMeasureStruct2 N → β)
    (h : artinGaloisDef_934 I (Setoid.ker f ⊓ Setoid.ker f') = artinGaloisDef_934 I (Setoid.ker f) + artinGaloisDef_934 I (Setoid.ker f')) (a : α) (b : β) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun c => (f (extend_2 I c), f' (extend_2 I c)) = (a, b)) =
      ComplexAnalyticNs196.card_abs_prod_le_lem (fun c => f (extend_2 I c) = a) * ComplexAnalyticNs196.card_abs_prod_le_lem fun c => f' (extend_2 I c) = b := by
  have ker : ∀ {γ : Type} (k : ConvexMeasureStruct2 N → γ), artinGaloisDef_934 I (Setoid.ker k) = ComplexAnalyticNs196.H fun c => k (extend_2 I c) := fun k =>
    (combinatorics_graph_eq_lem_270 I _).trans (ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using ComplexAnalyticNs196.combinatorics_graph_eq_lem_3342 h a b

theorem combinatorics_graph_exists_lem_138 {Y Y' : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I) {g : Equiv.Perm (ConvexMeasureStruct2 N)}
    (hg : Renaming g I) (h : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y')
    (h' : artinGaloisDef_934 I (Y ⊓ Y'.move g) = artinGaloisDef_934 I Y + artinGaloisDef_934 I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.combinatorics_graph_eq_lem_2218 hY').1
  obtain ⟨k, hk, e⟩ := convex_measure_eq_lem_6604 I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := combinatorics_graph_eq_lem_2090 (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have matrix_linear_le_lem_2468 := combinatorics_graph_eq_lem_2090 (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show ComplexAnalyticNs196.card_abs_prod_le_lem (fun c => Quotient.mk Y' (g.symm (extend_2 I c)) = b) = _ from
        combinatorics_graph_eq_lem_4750 hg.core_arithmetic_eq_lem_90 fun ω => Quotient.mk Y' ω = b, ← law, ComplexAnalyticNs196.card_abs_prod_le_lem, ComplexAnalyticNs196.card_abs_prod_le_lem,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at matrix_linear_le_lem_2468
      unfold IsCardExistsPred84
      convert matrix_linear_le_lem_2468.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem disjoint_exists_lem_22 {I : Finset CombinatoricsGraphNs16} {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I)
    (h : artinGaloisDef_934 I (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I Y') :
    ∃ (k : SchemesCurvesNs400 CombinatoricsGraphNs16) (I' : Finset CombinatoricsGraphNs16), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).ArtinGaloisNs2186 I' := by
  obtain ⟨I', g, hd, hg, h_step_hyp_47612, -⟩ := disjoint_exists_lem_38 I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).ArtinGaloisNs2186 I' := h_step_hyp_47612.ge.trans ((ConvexMeasureNs106.convex_measure_iff_lem_210 _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := combinatorics_graph_exists_lem_138 ((CombinatoricsGraphNs422.combinatorics_graph_le_lem_1876 left).trans hY)
    ((CombinatoricsGraphNs422.combinatorics_graph_le_lem_1876 left).trans hY') hg
    (by rw [combinatorics_graph_eq_lem_4932 left (le_inf hY hY'), combinatorics_graph_eq_lem_4932 left hY, combinatorics_graph_eq_lem_4932 left hY', h])
    (by rw [combinatorics_graph_eq_of_disjoint_lem_6 hd hY on, combinatorics_graph_eq_lem_4932 left hY, combinatorics_graph_eq_lem_4932 Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end PlacedTensorLiouville.CombinatoricsGraphNs1040
