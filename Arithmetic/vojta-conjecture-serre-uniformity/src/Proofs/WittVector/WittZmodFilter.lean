import Proofs.WittVector.WittMatrixZmod5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def zmodFinsetDef_20 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ)
    (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))), auxDef_1628 S U lam m ξ → auxDef_1628 S U lam o aux_sym_444 →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    (∃ I : Finset aux_sym_247, aux_sym_6593 p m ι 1 ∉ I ∧ DependsOn aux_sym_10208 (I : Set aux_sym_247)) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    (∃ N : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) true N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) ∧ N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1)) ∧
    ∃ N' : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) aux_sym_444
        (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω)) false N' ∧
      N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) ∧ N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0)

def AuxNs2604 : Prop := matrixZmodPrimeDef_2 → AuxNs2258 → zmodFinsetDef_20

def wittZmodFinsetDef : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ)
    (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (c : ℕ) (t : aux_sym_7932 p), auxDef_1628 S U lam m ξ → auxDef_1628 S U lam o aux_sym_444 →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    (∃ I : Finset aux_sym_247, aux_sym_6593 p m ι 1 ∉ I ∧ DependsOn aux_sym_10208 (I : Set aux_sym_247)) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    aux_sym_444 (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω))
             (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def auxDef_9787 : Prop := AuxNs3848 → AuxNs3101 → zmodFinsetDef_20 → zmodEventuallyFilterDef → wittZmodFinsetDef

def AuxNs6569 : Prop := wittZmodFinsetDef → primeNnrealDef_2 fun S U lam m => matrixZmodDef_29 S U lam m aux_decl_654

end aux_sym_5167.aux_sym_10058.AuxNs4129
