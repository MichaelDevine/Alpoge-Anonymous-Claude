import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesEqPart2

namespace AbelianSetting

namespace SchemesCurvesNs708

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {r : ℕ}

theorem closed_iff_of_mvpoly_poly_lem (c : A.WittSubspaceNs1084 (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.mvpolyPolyDef_444 j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, h_ne_zero_hyp_810, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of Algebraic2)) := inferInstanceAs (Nonempty (PrimeSpectrum Algebraic2))
  have hsub : Subsingleton (Spec (.of Algebraic2)) := inferInstanceAs (Subsingleton (PrimeSpectrum Algebraic2))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have zmodDef_48 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * value_2 P.left _ (c.mvpolyPolyDef_444 j q) := by
    intro j h
    have hyw : y = fun i => y j * value_2 P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul Algebraic2 P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.schemes_curves_eq_of_mvpoly_poly_lem_48 P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, SchemesCurvesNs668.schemes_curves_eq_of_mvpoly_poly_lem_112 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, schemes_curves_iff_lem_242 h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [zmodDef_48 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (schemes_curves_iff_lem_242 hdj _).1 ((htop _).2 hj)
    have h_step_hyp_59288 : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero h_ne_zero_hyp_810.ne_zero ((c.schemes_curves_iff_lem_68 h₀ j).1 hdj).ne_zero
    rw [zmodDef_48 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ h_step_hyp_59288))

end SchemesCurvesNs708

end AbelianSetting
