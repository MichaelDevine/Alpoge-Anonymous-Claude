import Proofs.WittVector.WittMatrixZmod2
import Proofs.Matrix.MatrixZmodPrime5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs3101 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)), auxDef_1628 S U lam m ξ →
    auxDef_1628 S U lam o aux_sym_444 → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (AuxNs265 p)), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
      (∀ k, ∃ r : ℤ, (p : AuxNs265 p) ^ (o + 1) ∣ w () k - r) →
      aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def zmodDef_136 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ)
    (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))), auxDef_1628 S U lam m ξ → auxDef_1628 S U lam o aux_sym_444 →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    (∃ N : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) true N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) ∧ N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1)) ∧
    ∃ N' : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) aux_sym_444
        (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω)) false N' ∧
      N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) ∧ N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0)

def auxDef_362 : Prop := matrixZmodPrimeDef_2 → AuxNs2258 → zmodDef_136

def zmodEventuallyFilterDef : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (aux_sym_7932 p)ˣ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (N N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      aux_sym_7087 (auxDef_4375 (N'.tor p D (auxDef_10369 D t⁻¹)) •
          S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))
        (auxDef_4375 (N.tor p D (auxDef_10369 D t)) •
          S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))
        (C / (p : ℝ) ^ D)

def wittZmodDef : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ)
    (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (c : ℕ) (t : aux_sym_7932 p), auxDef_1628 S U lam m ξ → auxDef_1628 S U lam o aux_sym_444 →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    aux_sym_444 (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω))
             (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def AuxNs3827 : Prop := AuxNs3848 → AuxNs3101 → zmodDef_136 → zmodEventuallyFilterDef → wittZmodDef

def auxDef_10282 : Prop := wittZmodDef → primeNnrealDef_2 fun S U lam m => matrixZmodDef_29 S U lam m aux_decl_654

end aux_sym_5167.aux_sym_10058.AuxNs4129
