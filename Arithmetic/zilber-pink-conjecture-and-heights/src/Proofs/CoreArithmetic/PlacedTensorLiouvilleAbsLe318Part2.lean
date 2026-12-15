module
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCalculusCoreArithmeticIff
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNePart2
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
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.matrix_mem_fld_2 _ _ (pure (a i)).1, core_arithmetic_le_of_matrix_lem_36 v fun i => (pure (a i)).2.1.trans_eq (Closed2.matrix_mem_lem_262 _)⟩

omit pure in
theorem core_arithmetic_le_lem_5630 (d : CoreArithmeticCalculusNs A ι) : d.eval V = ((submodule_abs_le_of_matrix_lem d.v fun i => V (d.a i)) ⊓ tensorLiouvilleDef_10 d.k ⊥).map d.p := by
  simp only [CoreArithmeticCalculusNs.eval, matrix_eq_lem_2326]

theorem core_arithmetic_le_lem_10 (d : CoreArithmeticCalculusNs A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := abs_le_lem_318 pure d.v d.a
  exact core_arithmetic_le_lem_5630 d ▸ ⟨T.matrix_mem_fld_2 _ _ (T.convex_measure_prop_of_matrix_lem_4 _ _ hC _ (T.bot_mem' _)),
    core_arithmetic_le_of_matrix_lem_12 _ (inf_le_left.trans ho)⟩

theorem core_arithmetic_eq_lem_24396 (d : CoreArithmeticCalculusNs A ι) : T.artinGaloisDef_56 (T.IsAbsExistsPred10 (d.eval V)) =
    T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := abs_le_lem_318 pure d.v d.a
  have h₁ := convex_measure_eq_of_matrix_lem_90 (fromRows d.k d.p) hC ho
  have h₂ := convex_measure_eq_of_matrix_lem_90 d.k hC ho
  simp only [convex_measure_eq_of_matrix_lem, core_arithmetic_eq_of_matrix_lem_222, ← inf_assoc] at h₁ h₂
  rw [core_arithmetic_le_lem_5630]
  linarith [convex_measure_eq_of_matrix_lem_90 d.p (T.convex_measure_prop_of_matrix_lem_4 d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def coreArithmeticDef_196 (d : CoreArithmeticCalculusNs A ι) : CoreArithmeticStruct246 T ι := coreArithmeticDef_1588 (d.eval V) (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2

theorem core_arithmetic_eq_lem_12174 (a : A) : (coreArithmeticDef_196 pure (CoreArithmeticCalculusNs.gen a)).1 = V a :=
  (congrArg T.IsAbsExistsPred10 (CoreArithmeticCalculusNs.matrix_eq_lem_812 V a)).trans (matrix_le_lem_184 (pure a))

theorem matrix_eq_lem_610 (d d' : CoreArithmeticCalculusNs A ι) : coreArithmeticDef_196 pure (d.convex_measure_prop_lem_8 d') = coreArithmeticDef_196 pure d ⊓ coreArithmeticDef_196 pure d' :=
  Subtype.ext <| (congrArg T.IsAbsExistsPred10 (CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4156 V d d')).trans <|
    convex_measure_eq_lem_5830 (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2 (core_arithmetic_le_lem_10 pure d').1 (core_arithmetic_le_lem_10 pure d').2

theorem matrix_le_lem_200 (t : Matrix κ ι ℤ) (d : CoreArithmeticCalculusNs A ι) : coreArithmeticDef_196 pure (d.map t) = matrixMonoMatrixDef t (coreArithmeticDef_196 pure d) := by
  refine Subtype.ext ((congrArg T.IsAbsExistsPred10 ((CoreArithmeticCalculusNs.core_arithmetic_eq_of_matrix_lem_12 V t d).trans ?_)).trans
    (convex_measure_eq_of_matrix_lem_50 t (core_arithmetic_le_lem_10 pure d).1 (core_arithmetic_le_lem_10 pure d).2).symm)
  rw [matrix_eq_lem_2326]
end

theorem core_arithmetic_le_of_matrix_lem_52 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (S.map t : M.Sub κ) (S'.map t) ≤ ConvexMeasureNs2062.convexMeasureDef_34 S S' :=
  ConvexMeasureNs2062.core_arithmetic_le_of_mono_lem_8 (fun _ _ => CoreArithmeticNs170.Sub.matrix_le_lem_6 t)
    (fun X Y h => by
      show ConvexMeasureNs826.matrixLinearDef_900 _ - ConvexMeasureNs826.matrixLinearDef_900 _ ≤ ConvexMeasureNs826.matrixLinearDef_900 _ - ConvexMeasureNs826.matrixLinearDef_900 _
      linarith [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t X, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t Y, ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_right (tensorLiouvilleDef_10 t (⊥ : M.Sub κ)) h)]) S S'

private theorem core_arithmetic_eq_of_matrix_lem_148 {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    matrixDef_148 v W = submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 ℚ v) W := by rw [ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_80]; rfl

theorem MatrixStruct76 (gen : ∀ (ι : Type) [Fintype ι], M.ConvexMeasureGenNs (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.ConvexMeasureNs26 (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.artinGaloisDef_56 (T.IsAbsExistsPred10 (submodule_abs_le_of_matrix_lem v fun i => V (a i))) = ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → CoreArithmeticStruct246 T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.artinGaloisDef_56 (f ι S).1 = ConvexMeasureNs826.matrixLinearDef_900 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (matrixMatrixDef_262 ℚ t)) = matrixMonoMatrixDef t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 {S | ∃ d : CoreArithmeticCalculusNs A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, sum_ne_zero_of_abs_lem⟩ => ⟨CoreArithmeticCalculusNs.mvpoly_poly_eq_lem_1350 top hB, sum_ne_zero_of_abs_lem⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → CoreArithmeticStruct246 T ι, (∀ d : CoreArithmeticCalculusNs A ι, f (d.eval U) = coreArithmeticDef_196 pure d) ∧
      (∀ S, ConvexMeasureNs2062.val (f S) = ConvexMeasureNs2062.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := ConvexMeasureNs2062.convex_measure_nonempty_lem (L := M.Sub ι) (L' := CoreArithmeticStruct246 T ι)
      (P := fun S X => ∃ d : CoreArithmeticCalculusNs A ι, d.eval U = S ∧ coreArithmeticDef_196 pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.artinGaloisDef_56 (T.IsAbsExistsPred10 _) = ConvexMeasureNs826.matrixLinearDef_900 _
        rw [core_arithmetic_eq_lem_24396 pure, CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4750 U d, rk, rk, core_arithmetic_eq_of_matrix_lem_148, core_arithmetic_eq_of_matrix_lem_148])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.convex_measure_prop_lem_8 d', CoreArithmeticCalculusNs.core_arithmetic_eq_lem_4156 U d d', matrix_eq_lem_610 pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, sum_ne_zero_of_abs_lem⟩ => ⟨B, ⟨_, d, hd, rfl⟩, sum_ne_zero_of_abs_lem⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      ConvexMeasureNs2062.convexMeasureDef_34 ((key ι).choose S) ((key ι).choose S') = ConvexMeasureNs2062.convexMeasureDef_34 S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [ConvexMeasureNs2062.core_arithmetic_eq_lem_2424, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (dense ι)
      (fun X Y => (iso κ _ _).trans_le (core_arithmetic_le_of_matrix_lem_52 _ X Y)) (fun X Y => (core_arithmetic_le_of_matrix_lem_92 t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← CoreArithmeticCalculusNs.matrix_eq_lem_812 U a, (key Unit).choose_spec.1, core_arithmetic_eq_lem_12174]
  · rintro _ ⟨d, rfl⟩
    rw [← CoreArithmeticCalculusNs.core_arithmetic_eq_of_matrix_lem_12, (key κ).choose_spec.1, (key ι).choose_spec.1, matrix_le_lem_200]

end CoreArithmeticNs3282
end PlacedTensorLiouville
