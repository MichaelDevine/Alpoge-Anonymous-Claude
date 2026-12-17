module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial

namespace AuxNs523

variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
  [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
  [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L]

theorem mvpoly_subalgebra_le_of_submodule_lem (h_step_11737 : mvpolySubalgebraDef_3) (hCS : mvpolySubmoduleLinIndepDef) (G : ℕ → ℕ)
    (P : ℕ → Subalgebra (MvPolynomial τ ℚ) L → Prop) (m₀ δ : ℕ) (e : Fin δ → L) (D : MvPolynomial τ ℚ)
    (h_step_47882 : Subalgebra (MvPolynomial τ ℚ) L) (hinj : Function.Injective (algebraMap (MvPolynomial τ ℚ) L))
    (he : LinearIndependent (MvPolynomial τ ℚ) e)
    (h_step_26703 : Subalgebra.toSubmodule h_step_47882 = Submodule.span (MvPolynomial τ ℚ) (Set.range e)) (hD : D ≠ 0)
    (h_step_46126 : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ h_step_47882) (aux_sym_2075 : aux_sym_6159 (Subalgebra.toSubmodule h_step_47882))
    (hP₀ : P m₀ h_step_47882)
    (aux_sym_5024 : ∀ k (O O' : Subalgebra (MvPolynomial τ ℚ) L), P (G^[k] m₀) O → h_step_47882 ≤ O →
      (O' : Set L) = aux_decl_480 (mvpolySubalgebraDef O D) → P (G^[k + 1] m₀) O') :
    ∃ j ≤ δ * D.totalDegree, ∃ O : Subalgebra (MvPolynomial τ ℚ) L, P (G^[j] m₀) O ∧ h_step_47882 ≤ O ∧
      (Subalgebra.toSubmodule O).FG ∧ ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O := by
  classical
  let Ok : Subalgebra (MvPolynomial τ ℚ) L → Prop := fun O =>
    (Subalgebra.toSubmodule O).FG ∧ h_step_47882 ≤ O ∧ aux_sym_6159 (Subalgebra.toSubmodule O)
  have hnext : ∀ O, Ok O → ∃ O' : Subalgebra (MvPolynomial τ ℚ) L, (O' : Set L) = aux_decl_480 (mvpolySubalgebraDef O D) ∧
      O ≤ O' ∧ (Subalgebra.toSubmodule O').FG ∧
      (aux_sym_6159 (Subalgebra.toSubmodule O) → aux_sym_6159 (Subalgebra.toSubmodule O')) ∧
      (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O) :=
    fun O hO => h_step_11737 τ L O D hO.1 hD fun x hx => hO.2.1 (h_step_46126 x hx)
  let aux_sym_3818 : {O // Ok O} → {O // Ok O} := fun O =>
    ⟨Classical.choose (hnext O.1 O.2), (Classical.choose_spec (hnext O.1 O.2)).2.2.1,
      O.2.2.1.trans (Classical.choose_spec (hnext O.1 O.2)).2.1,
      (Classical.choose_spec (hnext O.1 O.2)).2.2.2.1 O.2.2.2⟩
  have h_step_26347 : (Subalgebra.toSubmodule h_step_47882).FG := by
    rw [h_step_26703]; exact Submodule.fg_span (Set.finite_range e)
  let seq : ℕ → {O // Ok O} := fun k => aux_sym_3818^[k] ⟨h_step_47882, h_step_26347, le_rfl, aux_sym_2075⟩
  have hseq : ∀ k, seq (k + 1) = aux_sym_3818 (seq k) := fun k => Function.iterate_succ_apply' _ _ _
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
      exact aux_sym_5024 k _ _ ih (seq k).2.2.1 (Classical.choose_spec (hnext (seq k).1 (seq k).2)).1
  obtain ⟨j, hj, hle⟩ := hCS τ L δ e D (fun k => Subalgebra.toSubmodule (seq k).1) hinj he hD hmono
    (fun i => by
      show e i ∈ Subalgebra.toSubmodule (seq 0).1
      exact h_step_26703 ▸ Submodule.subset_span (Set.mem_range_self i))
    (fun k => (seq k).2.2.2)
    (fun k x hx => by
      have hint : IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg _ (seq k).2.1 x hx
      rw [← h_step_26703]; exact h_step_46126 x hint)
  refine ⟨j, hj, (seq j).1, hP j, (seq j).2.2.1, (seq j).2.1, ?_⟩
  have h := (Classical.choose_spec (hnext (seq j).1 (seq j).2)).2.2.2.2
  rw [hseq j] at hle
  exact h hle

end AuxNs523
end aux_sym_5167.AuxNs2876
