import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

open Set

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Hyperbolic (Space2)

variable {B Y : Type}

theorem mvpoly_poly_eq_lem_2634 (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) (x : B) (t : Space2 1) :
    MvPolynomial.eval t (mvpolyPolyAbsDef_26 C T q x).Δ = MvPolynomial.eval ![C.p x 0, t 0] T.Δ := by
  rw [mvpolyPolyAbsDef_26, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval t).comp (algebraMap ℂ (MvPolynomial (Fin 1) ℂ)) = RingHom.id ℂ := by ext; simp
  rw [this, MvPolynomial.eval₂_id]
  congr 2
  funext i
  fin_cases i <;> simp

theorem polynomial_rings_eq_lem_2884 (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) (x : B) :
    (T.slice (Pi.single 0 (C.p x 0))).Δ = (mvpolyPolyAbsDef_26 C T q x).Δ := by
  simp only [MatrixLinearNs626.slice, mvpolyPolyAbsDef_26]
  congr 2
  funext i
  fin_cases i <;> simp

theorem polynomial_rings_eq_lem_3460 (C : MatrixLinearNs626 B 1) (T : MatrixLinearNs626 Y 2) (q : Y → B) (x : B) (a : Space2 2) :
    (T.slice a).p = (mvpolyPolyAbsDef_26 C T q x).p := by
  funext y i
  fin_cases i
  rfl

variable [TopologicalSpace B] [TopologicalSpace Y] {C : MatrixLinearNs626 B 1} {T : MatrixLinearNs626 Y 2} {q : Y → B} {x : B} {f : Y → ℂ}

theorem PolynomialRingsNs1672.polynomial_rings_subset_lem_40 (h : PolynomialRingsNs1672 C T q) (x : B) :
    (mvpolyPolyAbsDef_26 C T q x).Ω ⊆ (T.slice (Pi.single 0 (C.p x 0))).Ω := by
  rintro y ⟨hy, rfl⟩
  exact ⟨hy, by simp [(h.2.2.2.1 y hy).2]⟩

theorem PolynomialRingsNs1672.polynomial_rings_prop_lem_1704 (h : PolynomialRingsNs1672 C T q) (hf : (T.slice (Pi.single 0 (C.p x 0))).ComplexAnalyticNs154 f) :
    (mvpolyPolyAbsDef_26 C T q x).ComplexAnalyticNs154 f := fun O σ hσ =>
  hf O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨h.polynomial_rings_subset_lem_40 x (hσ.2.2 ξ hξ).1,
    by rw [polynomial_rings_eq_lem_3460 C T q x]; exact (hσ.2.2 ξ hξ).2⟩⟩

theorem PolynomialRingsNs1672.polynomial_rings_prop_lem_498 (l : IsMvpolyPolyMatrixExistsPred160) (h : PolynomialRingsNs1672 C T q) (hx : x ∈ C.Ω) (hf : T.ComplexAnalyticNs154 f) :
    (mvpolyPolyAbsDef_26 C T q x).ComplexAnalyticNs154 f :=
  h.polynomial_rings_prop_lem_1704 (((l 1 Y T h.2.1).2 _ (by rw [polynomial_rings_eq_lem_2884 C T q x]; exact h.2.2.2.2 x hx)).2.2.1 f hf)

theorem PolynomialRingsNs1672.polynomial_rings_prop_lem_224 (l : IsMvpolyPolyMatrixExistsPred160) (h : PolynomialRingsNs1672 C T q) (hx : x ∈ C.Ω) (hf : T.MatrixLinearNs1264 f) :
    (mvpolyPolyAbsDef_26 C T q x).MatrixLinearNs1264 f := by
  obtain ⟨h1, a, c, hc⟩ :=
    ((l 1 Y T h.2.1).2 _ (by rw [polynomial_rings_eq_lem_2884 C T q x]; exact h.2.2.2.2 x hx)).2.2.2.1 f hf
  rw [polynomial_rings_eq_lem_2884 C T q x, polynomial_rings_eq_lem_3460 C T q x] at hc
  exact ⟨h.polynomial_rings_prop_lem_1704 h1, a, c, fun y hy => hc y (h.polynomial_rings_subset_lem_40 x hy)⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
