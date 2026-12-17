import Proofs.WittVector.WittMatrixDet10

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

def matrixDef_132 (y : AuxNs265 p) : Matrix Unit Bool (AuxNs265 p) := Matrix.of fun _ b => if b then y else 1

def zmodDef_166 (Z X : aux_sym_1797 → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → aux_sym_1797 → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def wittZmodNnrealDef_2 (ξ : matrixZmodNnrealDef_2 W n) (V : Bool → aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (aux_sym_7932 p)ˣ) (y : AuxNs265 p) (a : Unit × Fin n → ℝ≥0),
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((L z).tor p D (auxDef_10369 D t)) • ξ V (matrixDef_132 y) a)
      (ξ V (matrixDef_132 ((z.val : AuxNs265 p) + WittVector.teichmuller p ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) * (y - (z.val : AuxNs265 p)))) a)

def wittZmodNnrealDef (ξ : matrixZmodNnrealDef_2 W n) (V : Bool → aux_sym_1797 → ZMod (p ^ n)) (L : ZMod (p ^ n) → AuxNs5727 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : aux_sym_7932 p) (y : AuxNs265 p) (a : Unit × Fin n → ℝ≥0),
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (zmodDef_163 L D w (auxDef_13542 D t)) • ξ V (matrixDef_132 y) a)
      (ξ V (matrixDef_132 (y + WittVector.teichmuller p t * (w.val : AuxNs265 p))) a)

def wittEventuallyFilterDef {D : AuxNs413 W} (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) → ∀ z : AuxNs265 p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : AuxNs265 p, (WittVector.frobenius)^[D + o] x = z →
        aux_sym_7087 (auxDef_4375 (aux_decl_711 (fun y => (X.aux_sym_3472 y).map hφ) D x) • ((X.aux_sym_3472 0).map hφ).up)
          (ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) (matrixDef_132 z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end aux_sym_5167.aux_sym_10058.AuxNs4129
