import Proofs.NumberField.NumberFieldLogEnnreal8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_923 (box : logDef_47) (aux_sym_8904 : AuxNs2030.AuxNs2078) : logDef_59 := by
  intro A q n y z R hn hR aux_sym_10730 aux_sym_403 hy hz
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
  have hz' : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
  have col := mul_le_mul_of_nonneg_left (aux_sym_8904 A one_pos aux_sym_10730 aux_sym_403 hy' hz' q n hn) aux_sym_5417
  have part := (box A y z R hR aux_sym_10730 aux_sym_403 hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [AuxStruct6.logDef_120]
  nlinarith [part, col]

end aux_sym_5167.aux_sym_10058.AuxNs263
