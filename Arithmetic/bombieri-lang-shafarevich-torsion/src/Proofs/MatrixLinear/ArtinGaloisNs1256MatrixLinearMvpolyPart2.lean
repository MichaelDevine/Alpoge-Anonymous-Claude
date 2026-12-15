module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial

namespace MatrixLinearNs158

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem matrix_linear_prop_of_mvpoly_poly_lem_20 (h_step_hyp_13306 : IsMvpolyPolySubmoduleExistsPred16) (hCS : MvpolyPolyLinIndepStruct4) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (h_step_hyp_54108 : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (h_le_hyp_7466 : Subalgebra.toSubmodule h_step_hyp_54108 = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (h_step_hyp_52092 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ h_step_hyp_54108) (log_height_le_lem_26 : DivisorialModels (Subalgebra.toSubmodule h_step_hyp_54108))
    (hP₀ : P m₀ h_step_hyp_54108)
    (core_arithmetic_exists_lem_630 : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → h_step_hyp_54108 ≤ O →
      (O' : Set L) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ h_step_hyp_54108 ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ h_step_hyp_54108 ≤ O ∧ DivisorialModels (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = convexMeasureDef_76 (IsAbsMvpolyPolyExistsPred O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (DivisorialModels (Subalgebra.toSubmodule O) → DivisorialModels (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => h_step_hyp_13306 τ L O D hO.1 hD fun x hx => hO.2.1 (h_step_hyp_52092 x hx)
  let core_arithmetic_prop_lem_1306 : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have h_submodule_eq_hyp_6 : (Subalgebra.toSubmodule h_step_hyp_54108).FG := by
    rw [h_le_hyp_7466]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => core_arithmetic_prop_lem_1306^[k] ⟨h_step_hyp_54108, h_submodule_eq_hyp_6, le_rfl, log_height_le_lem_26⟩
  have hseq : ∀ k, seq (k + 1) = core_arithmetic_prop_lem_1306 (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone fun k => Subalgebra.toSubmodule (seq k).1 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [hseq k]
    exact (Classical.choose_spec (hnext (seq k).1 (seq k).2)).2.1
  have hP : ∀ k, P (G^[k] m₀) (seq k).1 := by
    intro k
    induction k with
    | zero => exact hP₀
    | succ k ih =>
      rw [hseq k]
      exact core_arithmetic_exists_lem_630 k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact h_le_hyp_7466 ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← h_le_hyp_7466]; exact h_step_hyp_52092 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end MatrixLinearNs158
end Arithmetic2.ArtinGaloisNs1256
