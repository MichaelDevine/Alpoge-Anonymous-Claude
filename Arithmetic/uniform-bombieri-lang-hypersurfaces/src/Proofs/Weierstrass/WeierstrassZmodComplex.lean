module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open aux_sym_4157

private lemma weierstrass_complex_lem_5 (Λ : PeriodPair) {w : ℂ} (hw : w ∉ Λ.lattice) :
    AnalyticAt ℂ Λ.weierstrassP w :=
  Λ.differentiableOn_weierstrassP.analyticAt (Λ.isClosed_lattice.isOpen_compl.mem_nhds hw)

theorem aux_lem_27531 : matrixZmodComplexDef_2 := by
  intro p _ Λ c z hz
  have factor : ∀ (i : Fin 2) (a : Fin 2 → ZMod p),
      AnalyticAt ℂ (fun w : Fin 2 → ℂ => Λ.weierstrassP (w i + aux_sym_728 Λ a)) z := by
    intro i a
    have affine : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i + aux_sym_728 Λ a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z |>.add
        analyticAt_const
    exact AnalyticAt.comp (f := fun w : Fin 2 → ℂ => w i + aux_sym_728 Λ a)
      (weierstrass_complex_lem_5 Λ (hz i a)) affine
  unfold matrixComplexSumDef_6
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => factor i (m i))

end AuxNs3019.AuxNs6114.AuxNs4897
