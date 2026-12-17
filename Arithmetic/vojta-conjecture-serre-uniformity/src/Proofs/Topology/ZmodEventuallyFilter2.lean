import Proofs.WittVector.WittMatrixZmod5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs1880 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : AuxNs5727 W.M),
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    aux_sym_6440.AuxNs3561 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.aux_sym_9054 else N'.aux_sym_9054)

def zmodDef_115 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (N N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    aux_sym_6440.AuxNs5301 (N'.up ⊞₂ N.up) (N'.aux_sym_9054 ⊞₂ N.aux_sym_9054)
      (S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))

def AuxNs2709 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.aux_sym_122 p D c'
      (S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))

end aux_sym_5167.aux_sym_10058.AuxNs4129
