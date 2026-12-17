import Proofs.ZMod.ZmodPrimeFinset3
import Proofs.ZMod.ZmodPrimeList2

noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_5167.E

variable {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m : ℕ}

theorem aux_lem_17460 (h : AuxNs3967.AuxNs327 T s m) : aux_sym_4781.AuxNs2484.AuxNs756 T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.aux_sym_1412⟩

def auxDef_2335 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : aux_sym_4781.AuxNs2484.AuxNs1676 T s m dp w ε) : AuxNs3967.AuxNs1724 T s m dp w ε where
  𝔏 := L.carrier
  rk := L.h_step_40215
  val := L.value
  Ψ := L.slope
  io := L.fld_1099
  aux_sym_9982 := L.fld_368
  eval_fld_2 := L.eval_fld
  aux_sym_1447 := L.fld_2342
  aux_sym_7907 := L.fld_1292
  aux_sym_3769 := L.fld_2329
  aux_sym_1935 := L.fld_1195
  top := L.aux_sym_2127
  aux_sym_9525 := L.fld_1729
  aux_sym_10867 := L.fld_1616
  con := L.fld_1755
  aux_sym_1049 := L.liouville

def auxDef_8917 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AuxNs3967.AuxNs1724 T s m dp w ε) : aux_sym_4781.AuxNs2484.AuxNs1676 T s m dp w ε where
  carrier := L.𝔏
  h_step_40215 := L.rk
  value := L.val
  slope := L.Ψ
  fld_1099 := L.io
  fld_368 := L.aux_sym_9982
  eval_fld := L.eval_fld_2
  fld_2342 := L.aux_sym_1447
  fld_1292 := L.aux_sym_7907
  fld_2329 := L.aux_sym_3769
  fld_1195 := L.aux_sym_1935
  aux_sym_2127 := L.top
  fld_1729 := L.aux_sym_9525
  fld_1616 := L.aux_sym_10867
  fld_1755 := L.con
  liouville := L.aux_sym_1049

end aux_sym_5167.AuxNs6095
