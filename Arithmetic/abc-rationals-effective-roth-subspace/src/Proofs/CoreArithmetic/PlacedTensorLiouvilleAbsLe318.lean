module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCalculusMatrixEq2326
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
namespace CoreArithmeticNs3282
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Matrix Closed2

variable {M : ConvexMeasureNs826.{0} ℚ} {T : Closed2} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.ConvexMeasureNs26 (V a))
include pure

theorem abs_le_lem_318 {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (submodule_abs_le_of_matrix_lem v fun i => V (a i)) ∈ T.C ρ ∧ (submodule_abs_le_of_matrix_lem v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨convex_measure_mem_of_matrix_lem_4 v fun _ => (pure _).1, core_arithmetic_le_of_matrix_lem_36 v fun _ => (pure _).2.1.trans (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).le⟩

omit pure in
theorem core_arithmetic_le_lem_5630 (d : CoreArithmeticCalculusNs A ι) : d.eval V = ((submodule_abs_le_of_matrix_lem d.v fun i => V (d.a i)) ⊓ tensorLiouvilleDef_10 d.k ⊥).map d.p := by
  rw [CoreArithmeticCalculusNs.eval, matrix_eq_lem_2326, matrix_eq_lem_2326, matrix_eq_lem_2326]

theorem core_arithmetic_le_lem_10 (d : CoreArithmeticCalculusNs A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := abs_le_lem_318 pure d.v d.a
  rw [core_arithmetic_le_lem_5630]
  exact ⟨T.matrix_mem_fld_2 _ _ (T.convex_measure_prop_of_matrix_lem_4 _ _ h.1 _ (T.bot_mem' _)), core_arithmetic_le_of_matrix_lem_12 _ (inf_le_left.trans h.2)⟩

theorem core_arithmetic_eq_lem_24396 (d : CoreArithmeticCalculusNs A ι) : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (d.eval V)) =
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := abs_le_lem_318 pure d.v d.a
  have h₁ := convex_measure_eq_of_matrix_lem_90 d.k hX ho
  have h₂ := convex_measure_eq_of_matrix_lem_90 (fromRows d.k d.p) hX ho
  have h₃ := convex_measure_eq_of_matrix_lem_90 d.p (T.convex_measure_prop_of_matrix_lem_4 d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← core_arithmetic_eq_of_matrix_lem_222] at h₃
  rw [← convex_measure_eq_of_matrix_lem, ← convex_measure_eq_of_matrix_lem, core_arithmetic_le_lem_5630]
  linarith

def coreArithmeticDef_196 (d : CoreArithmeticCalculusNs A ι) : CoreArithmeticStruct246 T ι := coreArithmeticDef_1588 (d.eval V) (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2

theorem core_arithmetic_eq_lem_12174 (a : A) : (coreArithmeticDef_196 pure (CoreArithmeticCalculusNs.gen a)).1 = V a := by
  change T.IsAbsExistsPred10 _ = _
  rw [CoreArithmeticCalculusNs.matrix_eq_lem_812, matrix_le_lem_184 (pure a)]

theorem matrix_eq_lem_610 (d d' : CoreArithmeticCalculusNs A ι) : coreArithmeticDef_196 pure (d.convex_measure_prop_lem_8 d') = coreArithmeticDef_196 pure d ⊓ coreArithmeticDef_196 pure d' := by
  refine Subtype.ext ?_
  change T.IsAbsExistsPred10 _ = T.IsAbsExistsPred10 _ ⊓ T.IsAbsExistsPred10 _
  rw [CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4156, convex_measure_eq_lem_5830 (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2 (core_arithmetic_le_lem_10 pure d').1 (core_arithmetic_le_lem_10 pure d').2]

theorem matrix_le_lem_200 (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) : coreArithmeticDef_196 pure (d.map t) = matrixMonoMatrixDef t (coreArithmeticDef_196 pure d) := by
  refine Subtype.ext ?_
  change T.IsAbsExistsPred10 _ = T.IsAbsExistsPred10 (Sub.map t (T.IsAbsExistsPred10 _))
  rw [CoreArithmeticCalculusNs.core_arithmetic_eq_of_matrix_lem_12, matrix_eq_lem_2326, convex_measure_eq_of_matrix_lem_50 t (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2]
end

theorem core_arithmetic_le_of_matrix_lem_52 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (S.map t : M.Sub κ) (S'.map t) ≤ ConvexMeasureNs2062.convexMeasureDef_34 S S' :=
  (le_add_of_nonneg_right (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _)).trans (ConvexMeasureNs826.core_arithmetic_le_of_matrix_lem_80 t S S')

theorem MatrixStruct76 (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.ConvexMeasureNs26 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v fun i => V (a i))) = ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → CoreArithmeticStruct246 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.artinGaloisDef_56 (f ι S).1 = ConvexMeasureNs826.matrixLinearDef_900 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (matrixMatrixDef_262 ℚ t)) = matrixMonoMatrixDef t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → CoreArithmeticStruct246 T ι → Prop := fun ι _ S X =>
    ∃ d : CoreArithmeticCalculusNs A ι, d.eval U = S ∧ coreArithmeticDef_196 pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.artinGaloisDef_56 (T.IsAbsExistsPred10 (d.eval V)) = ConvexMeasureNs826.matrixLinearDef_900 (M := M) (d.eval U)
    rw [core_arithmetic_eq_lem_24396 pure, CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4750, rk, rk, convex_measure_eq_of_matrix_lem_132, convex_measure_eq_of_matrix_lem_132]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.convex_measure_prop_lem_8 d', CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4156 U d d', matrix_eq_lem_610 pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, sum_ne_zero_of_abs_lem⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := CoreArithmeticCalculusNs.mvpoly_poly_eq_lem_1350 top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, sum_ne_zero_of_abs_lem⟩
  choose f ext schemes_curves_mem_lem_324 h_step_hyp_20644 using fun (ι : Type) [Fintype ι] => ConvexMeasureNs2062.convex_measure_nonempty_lem (val_eq ι) (inf ι) (dense ι)
  have IsSumZmodLePred8 : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), ConvexMeasureNs2062.convexMeasureDef_34 (f ι S) (f ι S') ≤ ConvexMeasureNs2062.convexMeasureDef_34 S S' := fun ι _ =>
    ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (Monotone.of_map_inf (h_step_hyp_20644 ι)) (schemes_curves_mem_lem_324 ι)
  refine ⟨f, fun a => ?_, schemes_curves_mem_lem_324, h_step_hyp_20644, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨CoreArithmeticCalculusNs.gen a, CoreArithmeticCalculusNs.matrix_eq_lem_812 U a, rfl⟩, core_arithmetic_eq_lem_12174]
  · refine ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (dense ι) (fun _ _ => (IsSumZmodLePred8 κ _ _).trans (core_arithmetic_le_of_matrix_lem_52 ..))
      (fun _ _ => (core_arithmetic_le_of_matrix_lem_92 ..).trans (IsSumZmodLePred8 ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, CoreArithmeticCalculusNs.core_arithmetic_eq_of_matrix_lem_12 U t d, rfl⟩, matrix_le_lem_200]

end CoreArithmeticNs3282
end PlacedTensorLiouville
