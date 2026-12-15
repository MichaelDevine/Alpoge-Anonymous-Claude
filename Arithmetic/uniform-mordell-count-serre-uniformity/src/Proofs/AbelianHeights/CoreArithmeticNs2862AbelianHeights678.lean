module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement

private lemma abelian_heights_prop_lem_678 (Λ : PeriodPair) {w : ℂ} (hw : w ∉ Λ.lattice) :
    AnalyticAt ℂ Λ.weierstrassP w :=
  Λ.differentiableOn_weierstrassP.analyticAt (Λ.isClosed_lattice.isOpen_compl.mem_nhds hw)

theorem zmod_eq_lem_974 : IsMatrixZmodEqPred := by
  intro p _ Λ c z hz
  have factor : ∀ (i : Fin 2) (a : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun w : Fin 2 → ℂ => Λ.weierstrassP (w i + polynomialRingsDef_88 Λ a)) z := by
    intro i a
    have affine : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i + polynomialRingsDef_88 Λ a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z |>.add
        analyticAt_const
    exact AnalyticAt.comp (f := fun w : Fin 2 → ℂ => w i + polynomialRingsDef_88 Λ a)
      (abelian_heights_prop_lem_678 Λ (hz i a)) affine
  unfold matrixSumMatrixDef_6
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => factor i (m i))

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
