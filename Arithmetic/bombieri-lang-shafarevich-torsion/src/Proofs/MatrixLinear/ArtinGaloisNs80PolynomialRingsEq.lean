import Proofs.PolynomialRings.ArtinGaloisNs80MatrixLinearNs1008

noncomputable section
namespace Arithmetic2.RelativeForm.ArtinGaloisNs80
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
variable {F : Type} [Field F]

namespace MatrixLinearNs2304

def polynomial_rings_eq_lem_4394 {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem submodule_eq_of_matrix_lem_12 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (polynomial_rings_eq_lem_4394 A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end MatrixLinearNs2304

open MatrixLinearNs2304 in
theorem matrix_linear_eq_lem_8940 : MatrixLinearNs2304 := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' F (polynomial_rings_eq_lem_4394 A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (polynomial_rings_eq_lem_4394 A ν ∘ a)) := by
    rw [h_mem_hyp_2074, submodule_eq_of_matrix_lem_12 A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (polynomial_rings_eq_lem_4394 A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, polynomial_rings_eq_lem_4394]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end Arithmetic2.RelativeForm.ArtinGaloisNs80
