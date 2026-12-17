import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

theorem aux_lem_8954 (h_step_22198 : AuxNs4893) (aux_sym_1799 : AuxNs2449)
    (product : AuxNs5653) (levels : auxDef_914) (base : auxDef_1200) :
    primeNnrealDef_2 fun S U lam _ => wittEventuallyFilterDef S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.aux_sym_9678; omega
  obtain ⟨aux_sym_4795, aux_sym_5807⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := h_step_22198 p W (o + 1) _ ξ _ (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) (fun y => (X.aux_sym_3472 y).map hφ)
    hξ.2 hξ.1.1 aux_sym_4795 aux_sym_5807
  have aux_sym_3254 := aux_sym_1799 p W (o + 1) _ ξ _ _ odd hξ.1.1 aux_sym_4795 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 aux_sym_4795 aux_sym_3254 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem aux_lem_25696 (h_step_22198 : AuxNs4893) (aux_sym_1799 : AuxNs2449)
    (product : AuxNs5653) (levels : auxDef_914) (base : auxDef_1200) (aux_sym_6569 : auxDef_11086) :
    auxDef_1396 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact aux_sym_6569 p W Dg S U lam m hU hI ok full agree
    (aux_lem_8954 h_step_22198 aux_sym_1799 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end aux_sym_5167.aux_sym_10058.AuxNs4129
