module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ Θ : Type}

namespace CombinatoricsGraphNs104

abbrev ConvexMeasureStruct130 (I : Finset CombinatoricsGraphNs16) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))

theorem convex_measure_eq_lem_3582 (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureStruct130 I) : IsPrimeLePred116 I (extend_2 I x) = x :=
  funext fun n => by simp [IsPrimeLePred116, extend_2, n.2]

theorem convex_measure_eq_lem_7540 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (ω : towerBound) :
    Z (extend_2 I (IsPrimeLePred116 I ω)) = Z ω :=
  h fun i hi => by simp [IsPrimeLePred116, extend_2, Finset.mem_coe.mp hi]

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n n.2

theorem convex_measure_eq_lem_7544 (I : Finset CombinatoricsGraphNs16) : Loc (IsPrimeLePred116 I) := ⟨I, convex_measure_eq_lem_6710 I⟩

theorem convex_measure_prop_lem_664 {Z : towerBound → Γ} {Z' : towerBound → Δ} {S : Set CombinatoricsGraphNs16} (h : DependsOn Z S)
    (h' : IsConvexMeasureEqPred184 Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem convex_measure_prop_lem_56 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16}
    (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) :
    DependsOn (mvpoly_poly_eq_lem_28 Z Z') ((I ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem convex_measure_exists_lem_434 (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem convex_measure_iff_lem_20 {Z : towerBound → Γ} {A : towerBound → Prop} (h : IsConvexMeasureEqPred184 A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem witt_subspace_eq_lem_1874 (g h : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h) Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) := rfl

theorem convex_measure_eq_lem_930 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ Z) = Z := by
  rw [← witt_subspace_eq_lem_1874, mul_inv_cancel]; rfl

private theorem convex_measure_iff_lem_126 {p : CombinatoricsGraphNs16 → Prop} {x y : towerBound} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem convex_measure_prop_lem_880 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) {Z : towerBound → Γ}
    (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) : DependsOn (convex_measure_eq_lem_1760 g Z) (I : Set CombinatoricsGraphNs16) :=
  fun x y hxy => h (convex_measure_iff_lem_126.1 (hg.core_arithmetic_eq_lem_90.2 x y (convex_measure_iff_lem_126.2 hxy)))

theorem CoreArithmeticStruct82 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ Renaming g.1 I :=
  let ⟨J, matrix_eq_zero_lem_168⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, matrix_eq_zero_lem_168.mono (by simp), hK.mono (by simp)⟩

theorem convex_measure_prop_lem_604 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CombinatoricsGraphNs16, DependsOn Z (I : Set CombinatoricsGraphNs16) ∧ DependsOn Z' (I : Set CombinatoricsGraphNs16) :=
  let ⟨J, matrix_eq_zero_lem_168⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, matrix_eq_zero_lem_168.mono (by simp), hK.mono (by simp)⟩

theorem measurable_card_eq_lem (I : Finset CombinatoricsGraphNs16) : Measurable (IsPrimeLePred116 I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem card_eq_lem_464 (I : Finset CombinatoricsGraphNs16) (x : ConvexMeasureStruct130 I) :
    (CoreArithmeticInjNs2.map (IsPrimeLePred116 I)).real {x} = 1 / Fintype.card (ConvexMeasureStruct130 I) := by
  rw [show CoreArithmeticInjNs2.map (IsPrimeLePred116 I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem convex_measure_eq_lem_6474 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun x => p (e x)) = ComplexAnalyticNs196.card_abs_prod_le_lem p := by
  classical simp [ComplexAnalyticNs196.card_abs_prod_le_lem, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg

theorem convex_measure_le_lem_142 (A : towerBound → Prop) : card_abs_prod_le_lem A ≤ 1 := measureReal_le_one

theorem convex_measure_eq_zero_lem_322 {A B : towerBound → Prop} (h : ∀ ω, A ω ↔ B ω) : card_abs_prod_le_lem A = card_abs_prod_le_lem B :=
  congrArg card_abs_prod_le_lem (funext fun ω => propext (h ω))

theorem convex_measure_eq_lem_1278 {A : towerBound → Prop} (h : ∀ ω, A ω) : card_abs_prod_le_lem A = 1 := by simp [card_abs_prod_le_lem, h]

theorem convex_measure_eq_zero_lem_50 {A : towerBound → Prop} (h : ∀ ω, ¬ A ω) : card_abs_prod_le_lem A = 0 := by simp [card_abs_prod_le_lem, h]

end CombinatoricsGraphNs104

theorem convex_measure_iff_lem_274 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} :
    DependsOn Z (I : Set CombinatoricsGraphNs16) ↔ ConvexMeasureNs106.ArtinGaloisNs2186 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.convex_measure_eq_lem_7476 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : IsConvexMeasureEqPred184 Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, CombinatoricsGraphNs104.convex_measure_prop_lem_664 hI h'⟩

theorem Loc.comp {Z : towerBound → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.convex_measure_eq_lem_7476 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z f)

theorem Loc.mvpoly_poly_eq_lem_28 {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Loc Z) (h' : Loc Z') : Loc (mvpoly_poly_eq_lem_28 Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', CombinatoricsGraphNs104.convex_measure_prop_lem_56 hI hI'⟩

theorem Loc.coreArithmeticDef_34 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.convex_measure_eq_lem_52 {Z : towerBound → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : CombinatoricsGraphNs104.ConvexMeasureStruct130 I => Z (extend_2 I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨IsPrimeLePred116 I ω, CombinatoricsGraphNs104.convex_measure_eq_lem_7540 hI ω⟩)

theorem convex_measure_eq_lem_5010 (g : convexMeasureDef_312) (Z : towerBound → Γ) : Setoid.ker (convex_measure_eq_lem_1760 g Z) = ConvexMeasureNs106.move g.1 (Setoid.ker Z) := rfl

theorem convex_measure_iff_lem_304 (I : Finset CombinatoricsGraphNs16) : Setoid.ker (IsPrimeLePred116 I) = coreArithmeticDef_826 I := rfl

theorem convex_measure_iff_lem_130 {g : convexMeasureDef_312} {Z : towerBound → Γ} : convex_measure_eq_lem_1760 g Z = Z ↔ g ∈ artin_galois_exists_of_submodule_lem (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [convex_measure_eq_lem_1760] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [convex_measure_eq_lem_1760] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.convex_measure_eq_lem_1760 {Z : towerBound → Γ} (h : Loc Z) (g : convexMeasureDef_312) : Loc (convex_measure_eq_lem_1760 g Z) :=
  (CombinatoricsGraphNs104.CoreArithmeticStruct82 h g).imp fun _ h => CombinatoricsGraphNs104.convex_measure_prop_lem_880 h.2 h.1

theorem abs_eq_lem_698 {A : towerBound → Prop} {I : Finset CombinatoricsGraphNs16} (h : DependsOn A (I : Set CombinatoricsGraphNs16)) :
    card_abs_prod_le_lem A = convexMeasureDef_588 I A := by
  classical rw [card_abs_prod_le_lem, convexMeasureDef_588, ComplexAnalyticNs196.card_abs_prod_le_lem, show {ω | A ω} = IsPrimeLePred116 I ⁻¹' ↑({x | A (extend_2 I x)} : Finset _)
    by ext ω; simp [CombinatoricsGraphNs104.convex_measure_eq_lem_7540 h ω],
    ← map_measureReal_apply (CombinatoricsGraphNs104.measurable_card_eq_lem I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [CombinatoricsGraphNs104.card_eq_lem_464, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem convex_measure_eq_lem_3330 (g : convexMeasureDef_312) {A : towerBound → Prop} (h : Loc A) : card_abs_prod_le_lem (convex_measure_eq_lem_1760 g A) = card_abs_prod_le_lem A := by
  open CombinatoricsGraphNs104 in
  obtain ⟨I, hAI, hg⟩ := CoreArithmeticStruct82 h g
  let e : ConvexMeasureStruct130 I → ConvexMeasureStruct130 I := fun x => convex_measure_eq_lem_1760 g (IsPrimeLePred116 I) (extend_2 I x)
  have he : Function.Surjective e := fun y => ⟨IsPrimeLePred116 I ((g : Equiv.Perm towerBound) (extend_2 I y)), by
    change convex_measure_eq_lem_1760 g (IsPrimeLePred116 I) (extend_2 I (IsPrimeLePred116 I _)) = y
    rw [convex_measure_eq_lem_7540 (convex_measure_prop_lem_880 hg (convex_measure_eq_lem_6710 I))]; simp [convex_measure_eq_lem_1760, convex_measure_eq_lem_3582]⟩
  rw [abs_eq_lem_698 (convex_measure_prop_lem_880 hg hAI), abs_eq_lem_698 hAI, convexMeasureDef_588, convexMeasureDef_588, ← convex_measure_eq_lem_6474
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (extend_2 I y)]
  exact congrArg _ (funext fun x => (convex_measure_eq_lem_7540 hAI _).symm)

namespace CombinatoricsGraphNs104

theorem measurable_abs_eq_lem_6 {A : towerBound → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_card_eq_lem I (Set.toFinite {x | A (extend_2 I x)}).measurableSet
  exact Set.ext fun ω => by simp [convex_measure_eq_lem_7540 hI ω]

theorem card_lt_lem_44 {A : towerBound → Prop} (h : Loc A) {ω : towerBound} (hω : A ω) : 0 < card_abs_prod_le_lem A := by
  obtain ⟨I, hI⟩ := h
  rw [abs_eq_lem_698 hI, convexMeasureDef_588, ComplexAnalyticNs196.card_abs_prod_le_lem]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨IsPrimeLePred116 I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨IsPrimeLePred116 I ω, by simp [convex_measure_eq_lem_7540 hI ω, hω]⟩

theorem sum_mem_lem_576 {Z : towerBound → Γ} {A : towerBound → Prop} (IsConvexMeasureExistsPred82 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, card_abs_prod_le_lem (fun ω => Z ω = c ∧ A ω) = card_abs_prod_le_lem A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [card_abs_prod_le_lem]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    measurable_abs_eq_lem_6 (A := fun ω => Z ω = c ∧ A ω) ((IsConvexMeasureExistsPred82.mvpoly_poly_eq_lem_28 hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem combinatorics_graph_eq_lem_4750 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    card_abs_prod_le_lem (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, card_abs_prod_le_lem fun ω => Z ω = c := by
  rw [← sum_mem_lem_576 IsConvexMeasureExistsPred82 (A := fun ω => P (Z ω)) (IsConvexMeasureExistsPred82.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => convex_measure_eq_zero_lem_322 fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem sum_mem_lem_1314 {Z : towerBound → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.convex_measure_eq_lem_52.toFinset, fun ω => by simp⟩

theorem sum_mem_lem_1544 {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, card_abs_prod_le_lem (fun ω => Z ω = c) = 1 := by
  simpa [convex_measure_eq_lem_1278] using
    sum_mem_lem_576 IsConvexMeasureExistsPred82 (A := fun _ => True) (IsConvexMeasureExistsPred82.comp fun _ => True) fun ω _ => hs ω

theorem convex_measure_eq_lem_1192 [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (P : Γ → Prop) :
    card_abs_prod_le_lem (fun ω => P (E ω)) = ComplexAnalyticNs196.card_abs_prod_le_lem P := by
  rw [combinatorics_graph_eq_lem_4750 h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, ComplexAnalyticNs196.card_abs_prod_le_lem, mul_one_div]

theorem convex_measure_eq_of_disjoint_lem_32 {A A' : towerBound → Prop} {I I' : Finset CombinatoricsGraphNs16}
    (h : DependsOn A (I : Set CombinatoricsGraphNs16)) (h' : DependsOn A' (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') :
    card_abs_prod_le_lem (fun ω => A ω ∧ A' ω) = card_abs_prod_le_lem A * card_abs_prod_le_lem A' := by
  have hind : ProbabilityTheory.IndepFun (IsPrimeLePred116 I) (IsPrimeLePred116 I') CoreArithmeticInjNs2 := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : towerBound) => id (ω n)) CoreArithmeticInjNs2 := by
      unfold CoreArithmeticInjNs2; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : towerBound → Prop} {J : Finset CombinatoricsGraphNs16} (hB : DependsOn B (J : Set CombinatoricsGraphNs16)) :
      {ω | B ω} = IsPrimeLePred116 J ⁻¹' {x | B (extend_2 J x)} := by
    ext ω; simp [convex_measure_eq_lem_7540 hB ω]
  simp only [card_abs_prod_le_lem, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end CombinatoricsGraphNs104

end PlacedTensorLiouville.MatrixLinearNs370
