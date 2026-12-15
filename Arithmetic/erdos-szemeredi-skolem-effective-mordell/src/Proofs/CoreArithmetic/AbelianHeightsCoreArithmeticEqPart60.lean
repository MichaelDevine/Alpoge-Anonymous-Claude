import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart7
import Proofs.CoreArithmetic.CoreArithmeticNs2522TowerConstants

namespace Arithmetic2.AbelianHeights

open _root_.CoreArithmeticNs2522

private theorem core_arithmetic_eq_lem_5350 :
    TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 9 fun p => coreArithmeticDef_1120 p.1 p.2 := by
  have hx : TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .ArtinGaloisStruct12 .fst fun _ => le_self_add
  have hy : TowerConstants (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .ArtinGaloisStruct12 .snd fun _ => le_add_self
  have g1 := hx.add (.const (c := 1) (by decide))
  have log_sum_prod_exists_lem := hy.pow (.const (c := 2) (by decide))
  have a := g1.mul log_sum_prod_exists_lem
  have complex_analytic_eq_lem_432 := a.pow (hx.mono (by decide))
  have b := (g1.mono (by decide)).mul complex_analytic_eq_lem_432
  have n := (hy.mono (by decide)).mul b
  have tg := (TowerConstants.const (c := 2) (by decide)).mul hx
  have h_eq_hyp_5080 := (hy.mono (by decide)).pow tg
  have polynomial_rings_not_lem_24 := n.pow (.const (c := 2) (by decide))
  have d := (TowerConstants.const (c := 2) (by decide)).mul polynomial_rings_not_lem_24
  have e := (TowerConstants.const (c := 4) (by decide)).pow (n.pow (tg.mono (by decide)))
  have f := d.mul (e.mono (by decide))
  have k := complex_analytic_eq_lem_432.pow (h_eq_hyp_5080.mono (by decide))
  exact f.mul (k.mono (by decide))

theorem core_arithmetic_eq_lem_10350 : IsCoreArithmeticLePred330 := fun g M =>
  (core_arithmetic_eq_lem_5350.core_arithmetic_le_lem_4914 (by decide) (g, M)).trans (ack_mono_left _ (by decide))

end Arithmetic2.AbelianHeights
