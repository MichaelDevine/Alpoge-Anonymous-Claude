module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart11
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticEq

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs3282
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem core_arithmetic_ne_lem_116 (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.tensorPower φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨tendsto_ne_lem_8 hS, (convex_measure_iff_lem_172 (T.submodule_lt_lem_10 φ _ convex_measure_le_lem_3976)).1 (tendsto_mem_lem_8 φ
    ((convex_measure_iff_lem_172 convex_measure_le_lem_3976).2 (by rw [T.matrix_linear_eq_zero_lem_1078]; exact ENNReal.zero_ne_top)))⟩) (T.convex_measure_le_lem_2974 S (T.o.pow ι) _)

theorem core_arithmetic_le_lem_2394 (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.coeffAbsSumDef S φ ≤ T.coeffAbsSumDef S' φ :=
  ENNReal.toReal_mono (core_arithmetic_ne_lem_116 hS' φ) (T.convex_measure_le_lem_2076 h _)

theorem core_arithmetic_le_lem_2348 (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.artinGaloisDef_56 S ≤ T.artinGaloisDef_56 S' := core_arithmetic_le_lem_2394 hS' h 1

theorem matrix_le_lem_184 (hS : T.ConvexMeasureNs26 S) : T.IsAbsExistsPred10 S = S := le_antisymm (convex_measure_le_lem_1360 hS.1 hS le_rfl) (tendsto_le_lem_8 hS.1 hS.2.1).2.1

theorem core_arithmetic_le_of_matrix_lem_12 (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (matrix_le_lem_6 t h).trans (sum_le_of_matrix_lem_28 t _)

theorem core_arithmetic_le_lem_334 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.coeffAbsSumDef S φ ≤ (T.rel S (T.coreArithmeticDef_804 φ S')).toReal + T.coeffAbsSumDef S' φ := by
  have h₁ : T.rel S (T.coreArithmeticDef_804 φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (core_arithmetic_ne_lem_116 hS φ) (T.convex_measure_le_lem_3936 S le_sup_right)
  unfold Closed2.coeffAbsSumDef
  rw [← ENNReal.toReal_add h₁ (core_arithmetic_ne_lem_116 hS' φ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h₁, core_arithmetic_ne_lem_116 hS' φ⟩) ?_
  exact (T.convex_measure_le_lem_2974 _ (T.coreArithmeticDef_804 φ S') _).trans_eq (by rw [Closed2.coreArithmeticDef_804, T.matrix_linear_eq_lem_12718])

theorem tendsto_eq_lem_96 {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.ConvexMeasureNs26 (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.coeffAbsSumDef (A x) φ) l (𝓝 (T.coeffAbsSumDef S φ))) :
    T.ConvexMeasureNs26 S ∧ Tendsto (fun x => T.artinGaloisDef_56 (A x)) l (𝓝 (T.artinGaloisDef_56 S)) := by
  have hr : Tendsto (fun x => T.artinGaloisDef_56 (A x)) l (𝓝 (T.artinGaloisDef_56 S)) := h 1
  refine ⟨(convex_measure_iff_lem_190 hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, hr⟩
  have e : ∀ x, T.coeffAbsSumDef (A x) φ = φ * T.artinGaloisDef_56 (A x) := fun x => (convex_measure_iff_lem_190 (hA x).1 (hA x).2.1).1 (hA x) φ hφ
  simpa only [e] using hr.const_mul φ

theorem tendsto_exists_of_mono_lem_6 {A : ℕ → T.Sub ι} (hA : ∀ n, T.ConvexMeasureNs26 (A n)) (mono : Monotone A) :
    ∃ S, T.ConvexMeasureNs26 S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.artinGaloisDef_56 (A n)) atTop (𝓝 (T.artinGaloisDef_56 S)) := by
  obtain ⟨⟨hS, up, least⟩, lim⟩ := tendsto_eq_of_mono_lem_4 (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun t => (hA _).1)
    (mono.comp Nat.floor_mono) convex_measure_le_lem_3976 fun t => (hA _).2.1
  set S := T.IsWittSubspaceExistsPred (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have hA' : ∀ n, A n ≤ S := fun n => by simpa using up _ ⟨(n : ℝ≥0), rfl⟩
  have ho : S ≤ T.o.pow ι := least _ convex_measure_le_lem_3976 (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendsto_eq_lem_96 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel S (T.coreArithmeticDef_804 φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using tendsto_const_nhds.sub r)
    tendsto_const_nhds (fun n => by linarith [core_arithmetic_le_lem_334 hS (hA n).1 φ]) (fun n => core_arithmetic_le_lem_2394 hS (hA' n) φ)

theorem tendsto_exists_lem_42 {A : ℕ → T.Sub ι} (hA : ∀ n, T.ConvexMeasureNs26 (A n)) (anti : Antitone A) :
    ∃ S, T.ConvexMeasureNs26 S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.artinGaloisDef_56 (A n)) atTop (𝓝 (T.artinGaloisDef_56 S)) := by
  obtain ⟨⟨hS, low, -⟩, lim⟩ := tendsto_eq_lem_182 (A := fun t : ℝ => A ⌊t⌋₊) (fun t => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.IsWittSubspaceExistsPred284 (Set.range fun t : ℝ => A ⌊t⌋₊)
  have hA' : ∀ n, S ≤ A n := fun n => by simpa using low _ ⟨(n : ℝ), rfl⟩
  have ho : S ≤ T.o.pow ι := (hA' 0).trans (hA 0).2.1
  refine (fun h => ⟨S, h.1, hA', h.2⟩) (tendsto_eq_lem_96 hA hS ho fun φ => ?_)
  have r : Tendsto (fun n : ℕ => (T.rel (A n) (T.coreArithmeticDef_804 φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using r.add (tendsto_const_nhds (x := T.coeffAbsSumDef S φ)))
    (fun n => core_arithmetic_le_lem_2394 (hA n).1 (hA' n) φ)
    (fun n => core_arithmetic_le_lem_334 (hA n).1 hS φ)

variable (T ι) in
def CoreArithmeticStruct246 : Type := {S : T.Sub ι // T.ConvexMeasureNs26 S}

def coreArithmeticDef_1588 (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : CoreArithmeticStruct246 T ι := ⟨T.IsAbsExistsPred10 S, (tendsto_le_lem_8 hS ho).1⟩

instance : SemilatticeInf (CoreArithmeticStruct246 T ι) := Subtype.semilatticeInf fun _ _ => ConvexMeasureNs26.convex_measure_prop_lem_8

theorem core_arithmetic_le_lem_1654 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (coreArithmeticDef_1588 S hS ho).1 := (tendsto_le_lem_8 hS ho).2.1

instance : Lattice (CoreArithmeticStruct246 T ι) where
  sup X Y := coreArithmeticDef_1588 (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (core_arithmetic_le_lem_1654 _ _)
  le_sup_right _ _ := le_sup_right.trans (core_arithmetic_le_lem_1654 _ _)
  sup_le X Y Z h h' := convex_measure_le_lem_1360 ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (CoreArithmeticStruct246 T ι))

theorem core_arithmetic_eq_lem_23258 (X Y : CoreArithmeticStruct246 T ι) : T.artinGaloisDef_56 (X ⊔ Y).1 + T.artinGaloisDef_56 (X ⊓ Y).1 = T.artinGaloisDef_56 X.1 + T.artinGaloisDef_56 Y.1 := by
  have := convex_measure_eq_lem_5210 X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [matrix_le_lem_184 X.2, matrix_le_lem_184 Y.2, matrix_le_lem_184 (X.2.convex_measure_prop_lem_8 Y.2)] at this

theorem core_arithmetic_eq_lem_3146 : StrictMono fun X : CoreArithmeticStruct246 T ι => T.artinGaloisDef_56 X.1 := fun X Y h =>
  (core_arithmetic_le_lem_2348 Y.2.1 h.le).lt_of_ne fun e => h.ne (Subtype.ext (X.2.abs_le_lem_12 Y.2 h.le e.ge))

instance : ConvexMeasureNs2062 (CoreArithmeticStruct246 T ι) where
  val X := T.artinGaloisDef_56 X.1
  matrix_linear_exists_of_matrix_lem_30 := core_arithmetic_eq_lem_23258
  strict := core_arithmetic_eq_lem_3146
  up A h _ := (tendsto_exists_of_mono_lem_6 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (tendsto_exists_lem_42 (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def matrixMonoMatrixDef (t : Matrix κ ι ℤ) (X : CoreArithmeticStruct246 T ι) : CoreArithmeticStruct246 T κ :=
  coreArithmeticDef_1588 (X.1.map t) (T.matrix_mem_fld_2 t _ X.2.1) (core_arithmetic_le_of_matrix_lem_12 t X.2.2.1)

theorem matrix_mono_eq_lem (t : Matrix κ ι ℤ) : Monotone (matrixMonoMatrixDef (T := T) t) := fun X Y h =>
  convex_measure_le_lem_1360 (T.matrix_mem_fld_2 t _ X.2.1) (matrixMonoMatrixDef t Y).2 ((matrix_le_lem_6 t h).trans (core_arithmetic_le_lem_1654 _ _))

theorem core_arithmetic_eq_of_matrix_lem_718 (hS : T.ConvexMeasureNs26 S) (t : Matrix κ ι ℤ) :
    T.artinGaloisDef_56 S = T.artinGaloisDef_56 (T.IsAbsExistsPred10 (S.map t)) + T.artinGaloisDef_56 (S ⊓ tensorLiouvilleDef_10 t ⊥) := by
  have := convex_measure_eq_of_matrix_lem_90 t hS.1 hS.2.1
  rwa [matrix_le_lem_184 hS, matrix_le_lem_184 (hS.convex_measure_prop_of_matrix_lem_4 t convex_measure_eq_zero_lem_876.1)] at this

theorem core_arithmetic_le_of_matrix_lem_92 (t : Matrix κ ι ℤ) (X Y : CoreArithmeticStruct246 T ι) : ConvexMeasureNs2062.convexMeasureDef_34 (matrixMonoMatrixDef t X) (matrixMonoMatrixDef t Y) ≤ ConvexMeasureNs2062.convexMeasureDef_34 X Y := by
  refine ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 (matrix_mono_eq_lem t) (fun a b h => ?_) X Y
  have hk : T.artinGaloisDef_56 (b.1 ⊓ tensorLiouvilleDef_10 t ⊥) ≤ T.artinGaloisDef_56 (a.1 ⊓ tensorLiouvilleDef_10 t ⊥) :=
    core_arithmetic_le_lem_2348 (a.2.convex_measure_prop_of_matrix_lem_4 t convex_measure_eq_zero_lem_876.1).1 (inf_le_inf_right _ h)
  show T.artinGaloisDef_56 (T.IsAbsExistsPred10 _) - T.artinGaloisDef_56 (T.IsAbsExistsPred10 _) ≤ T.artinGaloisDef_56 a.1 - T.artinGaloisDef_56 b.1
  linarith [core_arithmetic_eq_of_matrix_lem_718 a.2 t, core_arithmetic_eq_of_matrix_lem_718 b.2 t]

end CoreArithmeticNs3282
end PlacedTensorLiouville
