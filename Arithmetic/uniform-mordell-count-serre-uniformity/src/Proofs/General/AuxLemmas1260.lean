module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField20
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 AuxNs6114

theorem aux_lem_5956 (hκ : AuxNs3409) (hρ : AuxNs6167) (hM : matrixZmodPrimeDef_13)
    (hL : subringComplexFinsetDef_2) (hI : AuxNs1766) (hC : submoduleRingHomComplexDef) (hT : ringHomZmodPrimeDef_2)
    (hE : auxDef_10491) (hG : AuxNs3823) (hχ : AuxNs666) (hV : auxDef_8213)
    (hF : auxDef_7230) (hP : AuxNs5305) (hB : zmodPrimeLogDef_2) (hW : matrixZmodPrimeDef_9)
    (hU : zmodPrimeNormDef_2) (hA : AuxNs2795) (hθ : auxDef_3505) (hN : auxDef_4981)
    (hR : auxDef_9897) (loop : weierstrassMultisetDef_2) (change : weierstrassDef_73) (basis : weierstrassNumberFieldZmodDef)
    (group : weierstrassComplexDef_6) (ratio : weierstrassNumberFieldPrimeDef_20) : weierstrassNumberFieldMatrixDef_14 ∧ weierstrassNumberFieldFinrankDef_31 :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem aux_lem_9077 (hS : AuxNs4695) (hM : auxDef_11398) (hN : AuxNs5452)
    (hE : AuxNs5830) (hI : weierstrassDef_4) (hΛ : AuxNs6443) (hH : weierstrassNormExpDef)
    (hC : auxDef_4465) (hD : auxDef_4472) (hV : auxDef_14066) (hR : AuxNs506)
    (hF : auxDef_856) (hP : AuxNs5411) (aux_sym_5952 : auxDef_7930) (hL : AuxNs5036)
    (strip : AuxNs6621) (aux_sym_8326 : auxDef_9870) (h_step_2310 : AuxNs4024) (box : AuxNs4313)
    (hA : AuxNs2353) (zero : auxDef_6928) (aux_sym_4795 : weierstrassComplexDef_31) (short : weierstrassComplexNormDef_2)
    (group : weierstrassComplexDef_6) (basis : weierstrassNumberFieldZmodDef) (dichotomy : matrixSubgroupZmodDef_6)
    (dickson : matrixDetTraceDef_8) : auxDef_7105 :=
  have hd := hD group short hH hI (hC aux_sym_4795 group short hΛ hH)
  hE (hM aux_sym_4795 group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (aux_sym_5952 hP hd) (hA strip aux_sym_8326 (h_step_2310 hΛ) box) zero) hN

theorem aux_lem_4328 (hS : auxDef_4679) (hI : weierstrassNumberFieldFinrankDef_19)
    (hF : weierstrassNumberFieldPrimeDef_18) (hE : auxDef_7105) (A : ℕ → ℕ) (hA : ∀ d, aux_sym_6738 d (1 / 100) (A d)) :
    weierstrassNumberFieldFinrankDef_56 (fun d D => auxDef_4101 (10 ^ 700) 120 d (A d) D) ∧
      weierstrassPrimeDef_52 (auxDef_4101 (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end AuxNs3019
