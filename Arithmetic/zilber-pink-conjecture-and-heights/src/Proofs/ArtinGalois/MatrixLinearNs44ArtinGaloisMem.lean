import Proofs.CombinatoricsGraph.MatrixLinearNs44CombinatoricsGraphLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Matrix Set PureShimura.AbelianHeightsNs16
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)}

theorem artin_galois_mem_lem_138 {n : ℕ} (L : MatrixMatrixSumStruct n) (P) (α : CoreArithmeticNs1920 n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ matrix_linear_exists_of_coprime_lem_4 L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, PureShimura.L.matrix_linear_mem_lem_2534⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem abs_eq_lem_724 (n N : ℕ) : {U : MatrixLinearNs1520 n | ConvexMeasurePermNs U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (submoduleDef_248 (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem abs_exists_lem_536 (v : ConvexMeasureNs1330) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) (h : PolynomialRingsNs24 D.L D.y₀ Γ) (c : ConvexMeasureNs240 D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.PolynomialRingsLemmasNs s d J ∧ IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((abs_eq_lem_724 D.n ((d + 1) ^ e)).image fun U => abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (abelian_heights_le_lem_94 Γ) (matrix_linear_exists_lem_634 ⟨polynomial_rings_mem_lem_578 v.lv ((polynomial_rings_prop_lem_952 v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun matrix_linear_mem_lem_198 _) _).symm.trans (k.unique b))⟩
theorem artin_galois_exists_lem_180 (v : ConvexMeasureNs1330) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (g : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (c : ConvexMeasureNs240 D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.PolynomialRingsLemmasNs s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := artin_galois_iff_lem_538 v supp_coeff_eq_lem_16 g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem artin_galois_mem_lem_646 {y} (h : D.CombinatoricsGraphNs366 y) {m : ℕ} (L' : MatrixMatrixSumStruct m) (P) : y ∈ IsSubmoduleAbsExistsPred72 D.L L' P := by
  refine ⟨(⊤ : MatrixLinearNs1520 m).prod (D.submoduleDef_14 y), fun a u b w => ⟨trivial, (L.matrix_linear_eq_lem_13516 h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.matrix_linear_mem_of_submodule_lem_100 (W := ⊥) (fun a i z j => submodule_eq_zero_lem_6.le (L.submodule_iff_lem_144 (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.matrix_linear_eq_lem_13516 h.1).2.2 _ (L.submodule_iff_lem_144 u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.submodule_iff_lem_198 (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.matrix_linear_mem_lem_2534) ((L.submodule_iff_lem_198 (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.matrix_linear_eq_lem_13516 h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem artin_galois_eq_zero_lem_552 (v : ConvexMeasureNs1330) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) {S} (s : WittSubspaceNs904 D.L D.y₀ Γ S) {m : ℕ} (L' : MatrixMatrixSumStruct m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ IsSubmoduleAbsExistsPred72 D.L L' P) ∧ IsMvpolyPolyEqZeroPred34 D.L D.y₀ Γ (IsSubmoduleAbsExistsPred72 D.L L' P) S := by
  have h := polynomial_rings_prop_lem_952 v ar
  unfold IsMvpolyPolyEqZeroPred34 dim chains_2 Subvariety
  rw [h.e]
  refine ⟨fun d y u => artin_galois_mem_lem_646 (((v.abs_subset_lem D).2.1 y (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_24 ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.matrix_linear_le_lem_1994 v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.matrix_linear_eq_lem_274 v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, linear_recurrence_eq_lem_228⟩ := (CoreArithmeticNs192.PolynomialRingsNs1144.linear_recurrence_iff_lem_94.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.abs_subset_lem D).2.2 U y a) fun x t => linear_recurrence_eq_lem_228 x (l ⟨artin_galois_mem_lem_646 t.2 L' P, polynomial_rings_mem_lem_546 _ _ t.1⟩)))

end PureShimura.MatrixLinearNs44
