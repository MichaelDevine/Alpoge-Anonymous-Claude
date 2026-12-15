module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104
abbrev ConvexMeasureStruct130 (I : Finset CombinatoricsGraphNs16) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))

theorem convex_measure_eq_lem_3582 (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureStruct130 I) : IsPrimeLePred116 I (extend_2 I x) = x :=
  funext fun n => dite_eq_left n.2

theorem convex_measure_eq_lem_7540 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (ω : towerBound) :
    Z (extend_2 I (IsPrimeLePred116 I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n n.2

theorem convex_measure_eq_lem_7544 (I : Finset CombinatoricsGraphNs16) : Loc (IsPrimeLePred116 I) := ⟨I, convex_measure_eq_lem_6710 I⟩

theorem convex_measure_prop_lem_664 {Z : towerBound → Γ} {Z' : towerBound → Δ} {S : Set CombinatoricsGraphNs16} (h : DependsOn Z S) (h' : IsConvexMeasureEqPred184 Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem convex_measure_prop_lem_56 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) : DependsOn (mvpoly_poly_eq_lem_28 Z Z') ((I ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem convex_measure_exists_lem_434 (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem convex_measure_iff_lem_20 {Z : towerBound → Γ} {A : towerBound → Prop} (h : IsConvexMeasureEqPred184 A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end CombinatoricsGraphNs104

theorem convex_measure_iff_lem_274 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} :
    DependsOn Z (I : Set CombinatoricsGraphNs16) ↔ ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 e), fun h _ _ e => h (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 e)⟩

theorem Loc.convex_measure_eq_lem_7476 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) : Loc Z' :=
  h.imp fun _ hI => CombinatoricsGraphNs104.convex_measure_prop_lem_664 hI h'
theorem Loc.comp {Z : towerBound → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.convex_measure_eq_lem_7476 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z f)
theorem Loc.mvpoly_poly_eq_lem_28 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') : Loc (mvpoly_poly_eq_lem_28 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI hI'⟩
theorem Loc.coreArithmeticDef_34 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.convex_measure_eq_lem_52 {Z : towerBound → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extend_2 I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨IsPrimeLePred116 I ω, CombinatoricsGraphNs104.convex_measure_eq_lem_7540 hI ω⟩

theorem convex_measure_eq_lem_5010 (g : convexMeasureDef_312) (Z : towerBound → Γ) : Setoid.ker (convex_measure_eq_lem_1760 g Z) = ConvexMeasureNs106.move g.1 (Setoid.ker Z) := rfl
theorem convex_measure_iff_lem_304 (I : Finset CombinatoricsGraphNs16) : Setoid.ker (IsPrimeLePred116 I) = coreArithmeticDef_826 I := rfl
theorem convex_measure_iff_lem_130 {g : convexMeasureDef_312} {Z : towerBound → Γ} : convex_measure_eq_lem_1760 g Z = Z ↔ g ∈ artin_galois_exists_of_submodule_lem (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace CombinatoricsGraphNs104
theorem witt_subspace_eq_lem_1874 (g h : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h) Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) := rfl
theorem convex_measure_eq_lem_930 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem convex_measure_prop_lem_880 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) {Z : towerBound → Γ}
    (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) : DependsOn (convex_measure_eq_lem_1760 g Z) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ e => h (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 (hg.core_arithmetic_eq_lem_90.2 _ _ (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.2 e)))

theorem CoreArithmeticStruct82 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), matrix_eq_zero_lem_168.mono Finset.subset_union_right⟩

theorem convex_measure_prop_lem_604 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ DependsOn Z' (I : Set CombinatoricsGraphNs16) :=
  let ⟨I, hI⟩ := h.mvpoly_poly_eq_lem_28 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem measurable_card_eq_lem (I : Finset CombinatoricsGraphNs16) : Measurable (IsPrimeLePred116 I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem card_eq_lem_464 (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureStruct130 I) :
    (CoreArithmeticInjNs2.map (IsPrimeLePred116 I)).real {x} = 1 / Fintype.card (ConvexMeasureStruct130 I) := by
  have h : CoreArithmeticInjNs2.map (IsPrimeLePred116 I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem convex_measure_eq_lem_6474 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => p (e x)) = ComplexAnalyticNs196.card_abs_prod_le_lem p := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end CombinatoricsGraphNs104

theorem Loc.convex_measure_eq_lem_1760 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) : Loc (convex_measure_eq_lem_1760 g Z) :=
  let ⟨I, hI, hg⟩ := CombinatoricsGraphNs104.CoreArithmeticStruct82 h g
  ⟨I, CombinatoricsGraphNs104.convex_measure_prop_lem_880 hg hI⟩

theorem abs_eq_lem_698 {A : towerBound → Prop} {I : Finset CombinatoricsGraphNs16} (h : DependsOn A (I : Set CombinatoricsGraphNs16)) : card_abs_prod_le_lem A = convexMeasureDef_588 I A := by
  classical
  have e : {ω | A ω} = IsPrimeLePred116 I ⁻¹' (Finset.univ.filter fun x => A (extend_2 I x) : Finset (CombinatoricsGraphNs104.ConvexMeasureStruct130 I)) := by
    ext ω
    simp [CombinatoricsGraphNs104.convex_measure_eq_lem_7540 h]
  rw [card_abs_prod_le_lem, e, ← map_measureReal_apply (CombinatoricsGraphNs104.measurable_card_eq_lem I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [CombinatoricsGraphNs104.card_eq_lem_464, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold convexMeasureDef_588 ComplexAnalyticNs196.card_abs_prod_le_lem
  congr

theorem convex_measure_eq_lem_3330 (g : convexMeasureDef_312) {A : towerBound → Prop} (h : Loc A) : card_abs_prod_le_lem (convex_measure_eq_lem_1760 g A) = card_abs_prod_le_lem A := by
  obtain ⟨I, hI, hg⟩ := CombinatoricsGraphNs104.CoreArithmeticStruct82 h g
  let f : CombinatoricsGraphNs104.ConvexMeasureStruct130 I → CombinatoricsGraphNs104.ConvexMeasureStruct130 I := fun x => IsPrimeLePred116 I (g.1.symm (extend_2 I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (CombinatoricsGraphNs104.convex_measure_eq_lem_3582 I x).symm.trans (Eq.trans this (CombinatoricsGraphNs104.convex_measure_eq_lem_3582 I y))
  rw [abs_eq_lem_698 hI, abs_eq_lem_698 (CombinatoricsGraphNs104.convex_measure_prop_lem_880 hg hI), convexMeasureDef_588, convexMeasureDef_588,
    ← CombinatoricsGraphNs104.convex_measure_eq_lem_6474 (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extend_2 I x)]
  exact congrArg ComplexAnalyticNs196.card_abs_prod_le_lem (funext fun x => (CombinatoricsGraphNs104.convex_measure_eq_lem_7540 hI _).symm)

namespace CombinatoricsGraphNs104
theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg
theorem convex_measure_le_lem_142 (A : towerBound → Prop) : card_abs_prod_le_lem A ≤ 1 := measureReal_le_one
theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))
theorem convex_measure_eq_lem_1278 {A : towerBound → Prop} (h : ∀ ω, A ω) : card_abs_prod_le_lem A = 1 := by
  rw [card_abs_prod_le_lem, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem convex_measure_eq_zero_lem_50 {A : towerBound → Prop} (h : ∀ ω, ¬ A ω) : card_abs_prod_le_lem A = 0 := by
  rw [card_abs_prod_le_lem, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem measurable_abs_eq_lem_6 {A : towerBound → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = IsPrimeLePred116 I ⁻¹' {x | A (extend_2 I x)} := by
    ext ω
    simp [convex_measure_eq_lem_7540 hI]
  exact e ▸ measurable_card_eq_lem I MeasurableSet.of_discrete

theorem card_lt_lem_44 {A : towerBound → Prop} (h : Loc A) {ω : towerBound} (hω : A ω) : 0 < card_abs_prod_le_lem A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [abs_eq_lem_698 hI, convexMeasureDef_588, ComplexAnalyticNs196.card_abs_prod_le_lem]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨IsPrimeLePred116 I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [convex_measure_eq_lem_7540 hI] using hω

theorem sum_mem_lem_576 {Z : towerBound → Γ} {A : towerBound → Prop} (IsConvexMeasureExistsPred82 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, card_abs_prod_le_lem (fun ω => Z ω = c ∧ A ω) = card_abs_prod_le_lem A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [card_abs_prod_le_lem, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => measurable_abs_eq_lem_6 ((IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem combinatorics_graph_eq_lem_4750 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, card_abs_prod_le_lem fun ω => Z ω = c := by
  rw [← sum_mem_lem_576 (A := fun ω => P (Z ω)) IsConvexMeasureExistsPred82 (IsConvexMeasureExistsPred82.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => convex_measure_eq_zero_lem_322 fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem sum_mem_lem_1314 {Z : towerBound → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.convex_measure_eq_lem_52.toFinset, fun ω => by simp⟩

theorem sum_mem_lem_1544 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, card_abs_prod_le_lem (fun ω => Z ω = c) = 1 := by
  have h := sum_mem_lem_576 (A := fun _ => True) IsConvexMeasureExistsPred82 (IsConvexMeasureExistsPred82.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [convex_measure_eq_lem_1278 fun _ => trivial] at h
  simpa using h

theorem convex_measure_eq_lem_1192 [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (P : Γ → Prop) : card_abs_prod_le_lem (fun ω => P (E ω)) = ComplexAnalyticNs196.card_abs_prod_le_lem P := by
  rw [combinatorics_graph_eq_lem_4750 h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, ComplexAnalyticNs196.card_abs_prod_le_lem]
  simp [h.2, div_eq_mul_inv]

theorem convex_measure_eq_of_disjoint_lem_32 {A A' : towerBound → Prop} {I I' : Finset CombinatoricsGraphNs16} (h : DependsOn A (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn A' (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') : card_abs_prod_le_lem (fun ω => A ω ∧ A' ω) = card_abs_prod_le_lem A * card_abs_prod_le_lem A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : towerBound) => ω n) CoreArithmeticInjNs2 :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extend_2 I x)} {x | A' (extend_2 I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : towerBound) (n : I) => ω n) ⁻¹' {x | A (extend_2 I x)} = {ω | A ω} :=
    Set.ext fun ω => (convex_measure_eq_lem_7540 h ω).to_iff
  have e' : (fun (ω : towerBound) (n : I') => ω n) ⁻¹' {x | A' (extend_2 I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (convex_measure_eq_lem_7540 h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end CombinatoricsGraphNs104

end PlacedTensorLiouville.MatrixLinearNs370
