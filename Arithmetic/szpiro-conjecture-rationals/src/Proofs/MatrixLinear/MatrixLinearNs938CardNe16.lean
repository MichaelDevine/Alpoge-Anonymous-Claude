module

public import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs938
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section CoreArithmeticNs3872
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_ne_lem_16 : M.rel (⊤ : M.toCoreArithmeticNs170.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toCoreArithmeticNs170.Sub Unit) ⊥ := by
  rw [← card_eq_lem_356, matrix_linear_le_lem_1510, matrix_linear_eq_zero_lem_454]

theorem matrix_linear_ne_lem_66 : M.rel (⊤ : M.toCoreArithmeticNs170.Sub ι) ⊥ ≠ ∞ := by
  rw [card_ne_lem_16]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem core_arithmetic_ne_of_matrix_lem (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top matrix_linear_ne_lem_66 (core_arithmetic_le_lem_42 _ le_top bot_le)

theorem matrix_linear_ne_lem_54 (A B : ℕ → M.toCoreArithmeticNs170.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top matrix_linear_ne_lem_66 (iSup_le fun _ => core_arithmetic_le_lem_42 _ le_top bot_le)

abbrev mvpolyPolySuppDef (A : M.toCoreArithmeticNs170.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem matrix_linear_le_lem_1058 (A B : M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef A = (M.rel A B).toReal + mvpolyPolySuppDef (A ⊓ B) := by
  rw [mvpolyPolySuppDef, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.prop_fld_2318,
    ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _)]

theorem matrix_linear_eq_lem_2122 {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) : mvpolyPolySuppDef A = (M.rel A B).toReal + mvpolyPolySuppDef B := by
  rw [matrix_linear_le_lem_1058 A B, inf_eq_right.2 h]

theorem matrix_linear_le_lem_2374 (A B : M.toCoreArithmeticNs170.Sub ι) : mvpolyPolySuppDef (A ⊔ B) + mvpolyPolySuppDef (A ⊓ B) = mvpolyPolySuppDef A + mvpolyPolySuppDef B := by
  rw [matrix_linear_eq_lem_2122 (le_sup_right : B ≤ A ⊔ B), matrix_linear_eq_lem_12718, matrix_linear_le_lem_1058 A B, add_right_comm]

theorem tendsto_mono_exists_lem : StrictMono (mvpolyPolySuppDef : M.toCoreArithmeticNs170.Sub ι → ℝ) := fun A B h => by
  rw [matrix_linear_eq_lem_2122 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (core_arithmetic_ne_of_matrix_lem _ _)

theorem tendsto_exists_of_mono_lem (A : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => mvpolyPolySuppDef (A n)) atTop (𝓝 (mvpolyPolySuppDef B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (matrix_linear_ne_lem_54 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (mvpolyPolySuppDef B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (matrix_linear_eq_lem_2122 (M.strict (hB n)))

theorem tendsto_exists_lem_24 (A : ℕ → M.toCoreArithmeticNs170.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => mvpolyPolySuppDef (A n)) atTop (𝓝 (mvpolyPolySuppDef B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (matrix_linear_ne_lem_54 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (mvpolyPolySuppDef B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (matrix_linear_eq_lem_2122 (M.strict (hB n))).symm

@[reducible] def tensorLiouvilleDef_148 : ConvexMeasureNs2062 (M.toCoreArithmeticNs170.Sub ι) where
  val := mvpolyPolySuppDef
  matrix_linear_exists_of_matrix_lem_30 := matrix_linear_le_lem_2374
  strict := tendsto_mono_exists_lem
  up A h _ := tendsto_exists_of_mono_lem A h
  down A h _ := tendsto_exists_lem_24 A h

theorem core_arithmetic_exists_lem_18 (s : Set (M.toCoreArithmeticNs170.Sub ι)) : ∃ B, IsLUB s B :=
  letI := tensorLiouvilleDef_148 (M := M) (ι := ι)
  ConvexMeasureNs2062.mono_exists_lem_12 s

theorem convex_measure_exists_lem_416 (s : Set (M.toCoreArithmeticNs170.Sub ι)) : ∃ B, IsGLB s B :=
  letI := tensorLiouvilleDef_148 (M := M) (ι := ι)
  ConvexMeasureNs2062.convex_measure_exists_lem_86 s

theorem matrix_linear_eq_lem_5706 {A K : M.toCoreArithmeticNs170.Sub ι} {A' : M.toCoreArithmeticNs170.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    mvpolyPolySuppDef A = mvpolyPolySuppDef A' + mvpolyPolySuppDef (A ⊓ K) := by rw [matrix_linear_le_lem_1058 A K, ← h]
end CoreArithmeticNs3872

theorem matrix_eq_lem_654 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.suppSumDef (fun k => t k i) (U i)).1 =
      ((Sub.coreArithmeticDef_34 U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := matrix_linear_iff_lem_1240.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, matrix_linear_iff_lem_6.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : arithmeticAction M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (matrix_linear_iff_lem_1240.2 ⟨_, matrix_linear_iff_lem_6.1 hx i, rfl⟩)

section h_step_hyp_10516
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : BoundedLatticeHom L L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a)
include core_arithmetic_eq_lem_15176

theorem matrix_linear_eq_lem_4330 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_64 (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← core_arithmetic_eq_lem_15176 (s.sup _), map_finset_sup] at hs
  rw [core_arithmetic_eq_lem_15176]
  exact hs.le.trans (add_le_add (ConvexMeasureNs2062.convex_measure_le_lem_2072 (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem matrix_linear_eq_lem_3728 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CoreArithmeticExtendNs4.convex_measure_lt_lem_398 (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← core_arithmetic_eq_lem_15176 (s.inf _), map_finset_inf] at hs
  rw [core_arithmetic_eq_lem_15176]
  exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end h_step_hyp_10516

end PlacedTensorLiouville.MatrixLinearNs938
