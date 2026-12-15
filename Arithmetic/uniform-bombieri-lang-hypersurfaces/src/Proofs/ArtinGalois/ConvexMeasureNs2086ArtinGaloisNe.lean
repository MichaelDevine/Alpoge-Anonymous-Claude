import Proofs.CoreArithmetic.PolynomialRingsNs966LogEqPred2

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966.ConvexMeasureNs2086
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

variable {d : ℕ} (X : ConvexMeasureNs2086 d)

theorem artin_galois_ne_zero_lem_518 (i : Fin X.n) : X.T i ≠ 0 := fun h => X.basis.1.ne_zero i (by simp [h, X.zero])

theorem mvpoly_poly_ne_zero_lem_6 (b : Fin (d + 1)) : X.y b.succ ≠ 0 := fun h => Fin.succ_ne_zero b (X.injective (h.trans X.zero.symm))

abbrev idealDef_2 {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e)
    (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0) : Pair where
  K := X.K
  M := d
  x := X.y ∘ Fin.succ
  x_zero := X.one
  x_ne := X.mvpoly_poly_ne_zero_lem_6
  adjoin_x := by
    refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [X.zero]
    exact zero_mem _
  n := X.n
  deriv_sum_eq_of_coeff_lem := X.D
  r := 1
  g _ := g
  deg _ := e
  homogeneous _ := hg
  proper := ⟨0, h₀⟩

def index (i : Fin X.n) : Fin (d + 1) := (X.T i).pred (X.artin_galois_ne_zero_lem_518 i)

theorem mvpoly_poly_ne_zero_lem_28 {F : Type} (y : Fin (d + 2) → F) : (y ∘ Fin.succ) ∘ X.index = y ∘ X.T := by
  ext i
  simp [index]

variable {g : MvPolynomial (Fin (d + 1)) ℤ} {e : ℕ} (hg : g.IsHomogeneous e) (h₀ : aeval (X.y ∘ Fin.succ) g ≠ 0)

theorem artin_galois_eq_lem_8160 {s : ℕ} (h : X.ConvexMeasureNs1988 s X.y) (hs : Bounded2 s g) : IsWittSubspaceLePred70 s (X.idealDef_2 hg h₀) X.index := by
  refine ⟨(Nat.le_succ _).trans h.1, ?_, fun b => ?_, fun _ => hs⟩ <;> simp only [X.mvpoly_poly_ne_zero_lem_28]
  exacts [X.basis.1, h.2 _]

theorem matrixSumDef_8 : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (X.idealDef_2 hg h₀) X.index := fun i j => by
  simpa [index, @eq_comm _ i j] using X.dual j i

theorem abelian_heights_eq_lem_1862 (u : Fin X.n → X.K) : (X.idealDef_2 hg h₀).matrixDetDef_90 u = matrixLinearDef_1496 X.D u :=
  (Matrix.det_transpose _).symm

end Arithmetic2.MilnorWood.PolynomialRingsNs966.ConvexMeasureNs2086
