module

public import Proofs.CoreArithmetic.MatrixLinearSpanNsMatrixLe92

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearSpanNs
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem card_eq_lem_486 [DecidableEq ρ] (V : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
    exact submodule_iff_lem_6.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => suppSumDef (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine matrix_linear_iff_lem_1240.2 ⟨x i, submodule_iff_lem_6.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem matrix_eq_lem_1424 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = submodule_abs_le_of_matrix_lem v U ⊔ V.pow ρ := by
  rw [← card_eq_lem_486, submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_linear_eq_of_matrix_lem_1082 {N : CoreArithmeticNs170.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (submodule_abs_le_of_matrix_lem v U) = submodule_abs_le_of_matrix_lem v fun i => ψ.app Unit (U i) := by
  simp only [submodule_abs_le_of_matrix_lem, map_finset_sup, Function.comp_def, ψ.matrix_linear_mem_lem_858]

variable {I : Type} {N : I → CoreArithmeticNs170.{u} R}

private theorem matrix_linear_eq_lem_10816 {A : (coreArithmeticDef_34 N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (coreArithmeticDef_34 N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (IsSubmoduleIffPred52 S) = S p) → π.app ρ A = S p) :
    A = IsSubmoduleIffPred52 S := by
  obtain ⟨S', rfl⟩ := bij_eq_lem_42.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := matrix_linear_eq_lem_1164 (N := N) p
  rw [← h p π hπ, hπ]

theorem matrix_linear_eq_of_matrix_lem_962 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    submodule_abs_le_of_matrix_lem v (fun i => IsSubmoduleIffPred52 fun p => U p i) = IsSubmoduleIffPred52 fun p => submodule_abs_le_of_matrix_lem v (U p) :=
  matrix_linear_eq_lem_10816 fun p π hπ => by simp only [matrix_linear_eq_of_matrix_lem_1082, hπ]

theorem matrix_mono_exists_lem (V : ∀ p, (N p).Sub Unit) : (IsSubmoduleIffPred52 V).pow ρ = IsSubmoduleIffPred52 fun p => (V p).pow ρ :=
  matrix_linear_eq_lem_10816 fun p π hπ => by simp only [π.matrix_linear_eq_lem_890, hπ]
end Span

variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

theorem schemes_curves_exists_of_scheme_lem_6 (𝓛 : Finset T) (n : ℝ) : ∃ (M : ConvexMeasureNs826.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, Below 𝓛 (l i)) →
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (coreArithmeticDef_82 τ 𝓛 n).tendsto_surj_exists_lem
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l h_step_hyp_59840 hl => ?_⟩
  rw [← core_arithmetic_eq_of_matrix_lem_18 τ 𝓛 n h_step_hyp_59840 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [ConvexMeasureNs826.convex_measure_eq_lem_132, submodule_abs_le_of_matrix_lem, matrix_linear_eq_lem_11370, Finset.sup_univ_eq_iSup]

theorem matrix_mono_exists_lem_2 (𝓛 : Finset T) (n : ℝ) : ∃ (M : ConvexMeasureNs826.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (submodule_abs_le_of_matrix_lem v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := schemes_curves_exists_of_scheme_lem_6 τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have contNormDef : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← matrix_eq_lem_1424, ← τ.matrix_card_eq_lem_6 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := contNormDef (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [submodule_abs_le_of_matrix_lem, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.convex_measure_eq_zero_of_matrix_lem_6, zero_add] at empty
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, empty]
  exact congrArg _ (sub_eq_of_eq_add (contNormDef v l hl))

end PlacedTensorLiouville.MatrixLinearSpanNs
