import Proofs.WittVector.WittMatrixZmod2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs4893 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ)
    (Z X : aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M), MatrixZmodNnrealStruct ζ ξ κ → MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => zmodDef_166 Z X 0 b ω) → (∀ z, matrixZmodDef_40 ζ ξ (zmodDef_166 Z X z) false (L z)) →
    wittZmodNnrealDef_2 ξ (zmodDef_166 Z X 0) L

def AuxNs2449 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
    (V : Bool → aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M), p ≠ 2 → MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => V b ω) → wittZmodNnrealDef_2 ξ V L → wittZmodNnrealDef ξ V L

def AuxNs5653 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (m : ℕ) (ζ : AuxNs5297 W (m + 1)) (ξ : matrixZmodNnrealDef_2 W (m + 1))
    (V : Bool → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → AuxNs5727 W.M), MatrixZmodSumStruct ζ ξ →
    AuxNs2909 (fun ω b => V b ω) → wittZmodNnrealDef ξ V L → ∀ (z y : AuxNs265 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : AuxNs265 p, (WittVector.frobenius)^[D + m] x = z →
        aux_sym_7087 (auxDef_4375 (aux_decl_711 L D x) • ξ V (matrixDef_132 y) a) (ξ V (matrixDef_132 (y + z)) a) (c / (p : ℝ) ^ D)

def auxDef_914 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
    AuxNs2909 (fun ω b => zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0 b ω) ∧
    ∀ z, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) z) false
      ((X.aux_sym_3472 z).map hφ)

def auxDef_1200 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) →
    ((X.aux_sym_3472 0).map hφ).up =
      ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) (matrixDef_132 0) (Pi.single ((), Fin.last o) 1)

def auxDef_11086 : Prop := primeNnrealDef_2 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ aux_sym_444, auxDef_1628 S U lam o aux_sym_444) → (matrixZmodDef_29 S U lam m fun _ => True) → wittEventuallyFilterDef S U lam →
    ∀ ξ, auxDef_1628 S U lam m ξ → wittZmodEventuallyDef (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))

end aux_sym_5167.aux_sym_10058.AuxNs4129
