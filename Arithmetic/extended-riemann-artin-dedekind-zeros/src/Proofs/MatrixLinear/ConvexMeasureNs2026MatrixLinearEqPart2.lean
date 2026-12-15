module
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2026
variable {K : Type} [Field K] {M N P : ConvexMeasureNs826.{0} K}

theorem matrix_linear_eq_lem_11104 (A : M.Sub Unit) : (sum_eq_of_has_deriv_lem fun _ : Unit => A) = A := by
  refine (iInf_unique _).trans (CoreArithmeticNs170.Sub.ext fun x => CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.trans (Iff.of_eq ?_))
  exact congrArg (· ∈ A.1) (funext fun _ => (matrix_sum_iff_lem_12 _ _ _).trans (by simp))

theorem matrix_linear_eq_of_matrix_lem_1426 {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    arithmeticAction W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arithmeticAction W t :=
  LinearMap.ext fun x => funext fun k => by simp [matrix_sum_iff_lem_12, map_sum]

def TensorLiouvilleNs10.matrixLinearDef_46 (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    TensorLiouvilleNs10 M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  matrix_linear_eq_lem_1716 A B := Subtype.ext <| by
    change Submodule.map _ (A ⊔ B).1 = (_ ⊔ _ : N.Sub _).1
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200, Submodule.map_sup]
    rfl
  core_arithmetic_eq_lem_4674 t A := Subtype.ext <| by
    refine (Submodule.map_comp _ _ _).symm.trans ?_
    rw [← matrix_linear_eq_of_matrix_lem_1426, Submodule.map_comp]
    rfl
  IsSumZmodLePred8 {ι} _ A B h := by
    rw [← ConvexMeasureNs826.core_arithmetic_le_lem_3296 h, ← ConvexMeasureNs826.core_arithmetic_le_lem_3296 (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (rel ι A B h)
  matrix_linear_eq_lem_9968 ι _ := Subtype.ext <| by
    change Submodule.map _ (⊥ : M.Sub ι).1 = (⊥ : N.Sub ι).1
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_10, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.map_bot]

section MatrixLinearNs1734
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem matrix_linear_iff_of_submodule_lem_14 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    CoreArithmeticNs170.submoduleSubmoduleDef_12 A B S ≤ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B T ↔ S ≤ T := by
  refine ⟨fun h s hs => ?_, fun h _ ⟨hA, hS⟩ => ⟨hA, h hS⟩⟩
  choose v core_arithmetic_eq_lem_15176 using fun i => Submodule.Quotient.mk_surjective _ (s i)
  obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext core_arithmetic_eq_lem_15176
  exact (h (x := fun p => (v p.1).1 p.2) ⟨fun i => (v i).2, hs⟩).2

theorem matrix_linear_iff_lem_390 {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  refine ⟨fun ⟨_, h0⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun ((Submodule.mem_bot K).1 h0) i),
    fun hB => ⟨fun i => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h (hB i), (Submodule.mem_bot K).2 (funext fun i => ?_)⟩⟩
  exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).2 (hB i)

open Classical in
def matrixDef_320 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem matrix_linear_eq_of_matrix_lem_912 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => arithmeticAction M.W (matrixDef_320 ι t) x (i, k)) = arithmeticAction M.W t fun k => x (i, k) := by
  funext k
  simp only [matrix_sum_iff_lem_12, matrixDef_320, Fintype.sum_prod_type, ite_smul, zero_smul]
  exact (Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)).trans (by simp)

private def matrixDef_612 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)).W →ₗ[K] (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem P Q hQP (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)).W :=
  Submodule.mapQ _ _ ((arithmeticAction M.W t).restrict fun _ hx => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hA (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx, rfl⟩))
    fun _ hx => CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hB (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx, rfl⟩)

theorem matrix_linear_iff_of_matrix_lem_14 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : TensorLiouvilleNs10 (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)) (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem P Q hQP (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B T.1, ((fun k => x ((), k)) - arithmeticAction M.W t fun k => y ((), k)) ∈ Q.1 := by
  set F := matrixDef_612 hBA hQP t hA hB
  have key : ∀ (ι : Type) (S : Submodule K (ι → _)) (x : ι × κ' → M.W), x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 P Q (S.map (F.compLeft ι)) ↔
      ∃ y ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 A B S, ∀ i, ((fun k => x (i, k)) - arithmeticAction M.W t fun k => y (i, k)) ∈ Q.1 := by
    refine fun ι S x => ⟨fun ⟨hx, s, hs, he⟩ => ?_, fun ⟨y, ⟨hy, hs⟩, hxy⟩ => ?_⟩
    · choose v core_arithmetic_eq_lem_15176 using fun i => Submodule.Quotient.mk_surjective _ (s i)
      obtain rfl : (fun i => Submodule.Quotient.mk (v i)) = s := funext core_arithmetic_eq_lem_15176
      exact ⟨fun p => (v p.1).1 p.2, ⟨fun i => (v i).2, hs⟩,
        fun i => (Submodule.Quotient.eq (Q.1.comap P.1.subtype)).1 (congrFun he i).symm⟩
    · have hx : ∀ i, (fun k => x (i, k)) ∈ P.1 := fun i => by
        simpa using P.1.add_mem (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hQP (hxy i)) (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 hA (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hy i, rfl⟩))
      exact ⟨hx, _, hs, funext fun i => ((Submodule.Quotient.eq (Q.1.comap P.1.subtype)).2 (hxy i)).symm⟩
  have eq : ∀ (ι : Type) [Fintype ι] (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)).Sub ι),
      CoreArithmeticNs170.submoduleSubmoduleDef_12 P Q (S.1.map (F.compLeft ι)) = ((CoreArithmeticNs3872.lift S).map (matrixDef_320 ι t) ⊔ Q.polynomial_rings_eq_lem_4394 ι).1 := by
    intro ι _ S
    ext x
    have e : ∀ y i, (fun k => (x - arithmeticAction M.W (matrixDef_320 ι t) y) (i, k)) = (fun k => x (i, k)) - arithmeticAction M.W t fun k => y (i, k) :=
      fun y i => by rw [← matrix_linear_eq_of_matrix_lem_912]; rfl
    rw [key, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200, Submodule.mem_sup]
    refine ⟨fun ⟨y, hy, hxy⟩ => ⟨_, CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨y, hy, rfl⟩, _, CoreArithmeticNs170.Sub.core_arithmetic_iff_of_matrix_lem_14.2 fun i => e y i ▸ hxy i,
      add_sub_cancel _ _⟩, fun ⟨_, hz, q, hq, hx⟩ => ?_⟩
    obtain ⟨y, hy, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hz
    exact ⟨y, hy, fun i => e y i ▸ (eq_sub_of_add_eq' hx ▸ CoreArithmeticNs170.Sub.core_arithmetic_iff_of_matrix_lem_14.1 hq i)⟩
  refine ⟨TensorLiouvilleNs10.matrixLinearDef_46 F (fun ι _ S => (congrArg (· ∈ M.D (ι × κ')) (eq ι S)).mpr (Subtype.prop _)) fun ι _ S T _ => ?_,
    fun T x => (key Unit _ x).trans (exists_congr fun _ => and_congr_right fun _ => Unique.forall_iff)⟩
  rw [CoreArithmeticNs3872.convex_measure_iff_lem_162]
  calc _ = M.rel ((CoreArithmeticNs3872.lift S).map (matrixDef_320 ι t) ⊔ Q.polynomial_rings_eq_lem_4394 ι) ((CoreArithmeticNs3872.lift T).map (matrixDef_320 ι t) ⊔ Q.polynomial_rings_eq_lem_4394 ι) :=
        congrArg₂ _ (Subtype.ext (eq ι S)) (Subtype.ext (eq ι T))
    _ ≤ _ := (M.convex_measure_le_lem_2880 _ _ _).trans (M.convex_measure_le_of_mono_lem _ _ _)
end MatrixLinearNs1734

end PlacedTensorLiouville.ConvexMeasureNs2026
