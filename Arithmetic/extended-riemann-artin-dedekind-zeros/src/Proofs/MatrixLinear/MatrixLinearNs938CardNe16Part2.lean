module

public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section CoreArithmeticNs3872
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_ne_lem_16 :
    M.rel (⊤ : M.toCoreArithmeticNs170.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toCoreArithmeticNs170.Sub Unit) ⊥ := by
  simpa using card_eq_lem_356 M.toCoreArithmeticNs3730 ι (⊤ : M.toCoreArithmeticNs170.Sub Unit) ⊥

theorem matrix_linear_ne_lem_66 : M.rel (⊤ : M.toCoreArithmeticNs170.Sub ι) ⊥ ≠ ∞ :=
  card_ne_lem_16 (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem core_arithmetic_ne_of_matrix_lem (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top matrix_linear_ne_lem_66 (core_arithmetic_le_lem_42 M.toCoreArithmeticNs3730 le_top bot_le)

theorem matrix_linear_ne_lem_54 (A B : ℕ → M.toCoreArithmeticNs170.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top matrix_linear_ne_lem_66 (iSup_le fun _ => core_arithmetic_le_lem_42 M.toCoreArithmeticNs3730 le_top bot_le)

abbrev mvpolyPolySuppDef (A : M.toCoreArithmeticNs170.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem matrix_linear_le_lem_1058 (A B : M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef A = (M.rel A B).toReal + mvpolyPolySuppDef (A ⊓ B) := by
  unfold mvpolyPolySuppDef
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.prop_fld_2318,
    ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _)]

theorem matrix_linear_eq_lem_2122 {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) : mvpolyPolySuppDef A = (M.rel A B).toReal + mvpolyPolySuppDef B := by
  rw [matrix_linear_le_lem_1058 A B, inf_eq_right.2 h]

theorem matrix_linear_le_lem_2374 (A B : M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef (A ⊔ B) + mvpolyPolySuppDef (A ⊓ B) = mvpolyPolySuppDef A + mvpolyPolySuppDef B := by
  rw [matrix_linear_eq_lem_2122 (le_sup_right : B ≤ A ⊔ B), matrix_linear_eq_lem_12718 M.toCoreArithmeticNs3730 A B, matrix_linear_le_lem_1058 A B]
  ring

theorem tendsto_mono_exists_lem : StrictMono (mvpolyPolySuppDef : M.toCoreArithmeticNs170.Sub ι → ℝ) := fun A B hAB => by
  rw [matrix_linear_eq_lem_2122 hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (core_arithmetic_ne_of_matrix_lem B A)]

theorem tendsto_exists_of_mono_lem (A : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => mvpolyPolySuppDef (A n)) atTop (𝓝 (mvpolyPolySuppDef B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (matrix_linear_ne_lem_54 A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (matrix_linear_eq_lem_2122 (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem tendsto_exists_lem_24 (A : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => mvpolyPolySuppDef (A n)) atTop (𝓝 (mvpolyPolySuppDef B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (matrix_linear_ne_lem_54 (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => matrix_linear_eq_lem_2122 (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def tensorLiouvilleDef_148 : ConvexMeasureNs2062 (M.toCoreArithmeticNs170.Sub ι) where
  val := mvpolyPolySuppDef
  matrix_linear_exists_of_matrix_lem_30 := matrix_linear_le_lem_2374
  strict := tendsto_mono_exists_lem
  up A h _ := tendsto_exists_of_mono_lem A h
  down A h _ := tendsto_exists_lem_24 A h

theorem core_arithmetic_exists_lem_18 (s : Set (M.toCoreArithmeticNs170.Sub ι)) : ∃ B, IsLUB s B :=
  @ConvexMeasureNs2062.mono_exists_lem_12 _ _ (tensorLiouvilleDef_148 (M := M) (ι := ι)) _ s

theorem convex_measure_exists_lem_416 (s : Set (M.toCoreArithmeticNs170.Sub ι)) : ∃ B, IsGLB s B :=
  @ConvexMeasureNs2062.convex_measure_exists_lem_86 _ _ (tensorLiouvilleDef_148 (M := M) (ι := ι)) _ s

theorem matrix_linear_eq_lem_5706 {A K : M.toCoreArithmeticNs170.Sub ι} {A' : M.toCoreArithmeticNs170.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    mvpolyPolySuppDef A = mvpolyPolySuppDef A' + mvpolyPolySuppDef (A ⊓ K) := by
  simpa only [mvpolyPolySuppDef, h] using matrix_linear_le_lem_1058 A K
end CoreArithmeticNs3872

theorem matrix_eq_lem_654 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.suppSumDef (fun k => t k i) (U i)).1 =
      ((Sub.coreArithmeticDef_34 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
    refine Sub.polynomial_rings_iff_lem_6.2 ⟨fun p => if p.2 = i then w else 0, Sub.matrix_linear_iff_lem_6.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.polynomial_rings_iff_lem_6.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.matrix_linear_iff_lem_1240.2 ⟨x ((), i), Sub.matrix_linear_iff_lem_6.1 hx i, rfl⟩) using 1
    ext k
    simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type]

section h_step_hyp_10516
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : BoundedLatticeHom L L')
  (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a)
include core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_lem_4330 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)]; 
    
    exact this _
  intro J a
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [core_arithmetic_eq_lem_15176]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_64 a hε
  have := ConvexMeasureNs2062.convex_measure_le_lem_2072 ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [core_arithmetic_eq_lem_15176 (s.sup a)]

theorem matrix_linear_eq_lem_3728 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (OrderHomClass.mono f).map_iInf_le ?_
  rw [core_arithmetic_eq_lem_15176]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_398 a hε
  have := ConvexMeasureNs2062.convex_measure_le_lem_2072 ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [core_arithmetic_eq_lem_15176 (s.inf a)]
end h_step_hyp_10516

end PlacedTensorLiouville.MatrixLinearNs938
