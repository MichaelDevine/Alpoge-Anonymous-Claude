module
public import Proofs.CoreArithmetic.MatrixLinearSpanNsMatrixLe92Part2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearSpanNs
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem matrix_linear_iff_lem_1240 {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (suppSumDef v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [suppSumDef, Sub.map, funext_iff, matrix_sum_iff_lem_12]

theorem card_eq_lem_486 [DecidableEq ρ] (V : M.Sub Unit) : submodule_abs_le_of_matrix_lem (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := matrix_linear_iff_lem_1240.1 hx
    exact (deriv_coeff_nat_deg_le_lem_6 _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => suppSumDef (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (matrix_linear_iff_lem_1240.2 ⟨_, (deriv_coeff_nat_deg_le_lem_6 x).1 hx k, rfl⟩)

theorem matrix_eq_lem_1424 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    submodule_abs_le_of_matrix_lem (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = submodule_abs_le_of_matrix_lem v U ⊔ V.pow ρ := by
  rw [← card_eq_lem_486]
  simp only [submodule_abs_le_of_matrix_lem, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_linear_eq_of_matrix_lem_1082 {N : CoreArithmeticNs170.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (submodule_abs_le_of_matrix_lem v U) = submodule_abs_le_of_matrix_lem v fun i => ψ.app Unit (U i) := by
  simp only [submodule_abs_le_of_matrix_lem, Hom.matrix_linear_eq_lem_10190, Hom.matrix_linear_mem_lem_858]

variable {I : Type} {N : I → CoreArithmeticNs170.{u} R}

theorem matrix_linear_eq_of_matrix_lem_962 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    submodule_abs_le_of_matrix_lem v (fun i => IsSubmoduleIffPred52 fun p => U p i) = IsSubmoduleIffPred52 fun p => submodule_abs_le_of_matrix_lem v (U p) := by
  simp only [submodule_abs_le_of_matrix_lem, suppSumDef, ← matrix_eq_lem_1476]
  exact (map_finset_sup (⟨⟨IsSubmoduleIffPred52, matrix_linear_eq_lem_7894⟩, matrix_eq_lem_1068⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg IsSubmoduleIffPred52 (funext fun p => Finset.sup_apply _ _ p))

theorem matrix_mono_exists_lem (V : ∀ p, (N p).Sub Unit) : (IsSubmoduleIffPred52 V).pow ρ = IsSubmoduleIffPred52 fun p => (V p).pow ρ := by
  simp only [submodule_le_lem_2, ← matrix_linear_eq_of_matrix_lem_1148]
  exact (map_finset_inf (⟨⟨IsSubmoduleIffPred52, matrix_linear_eq_lem_8580⟩, matrix_linear_eq_lem_4438⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg IsSubmoduleIffPred52 (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : ConvexMeasureNs1812 T)

theorem schemes_curves_exists_of_scheme_lem_6 (𝓛 : Finset T) (n : ℝ) : ∃ (M : ConvexMeasureNs826.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, Below 𝓛 (l i)) →
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (coreArithmeticDef_82 τ 𝓛 n).tendsto_surj_exists_lem
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l h_step_hyp_59840 hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [submodule_abs_le_of_matrix_lem, h, ← core_arithmetic_eq_of_matrix_lem_18 τ 𝓛 n h_step_hyp_59840 hl v]
  rfl

theorem matrix_mono_exists_lem_2 (𝓛 : Finset T) (n : ℝ) : ∃ (M : ConvexMeasureNs826.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (submodule_abs_le_of_matrix_lem v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := schemes_curves_exists_of_scheme_lem_6 τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → ConvexMeasureNs826.matrixLinearDef_900 (M := M) (submodule_abs_le_of_matrix_lem v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← matrix_eq_lem_1424, ← τ.matrix_card_eq_lem_6 φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.convex_measure_eq_zero_of_matrix_lem_6 φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [submodule_abs_le_of_matrix_lem, hr, ConvexMeasureNs826.card_eq_lem_550] using h
  rw [ConvexMeasureNs826.convex_measure_eq_lem_6992, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, key v l hl, ConvexMeasureNs826.card_eq_lem_550, hw1,
    add_sub_cancel_right]

end PlacedTensorLiouville.MatrixLinearSpanNs
