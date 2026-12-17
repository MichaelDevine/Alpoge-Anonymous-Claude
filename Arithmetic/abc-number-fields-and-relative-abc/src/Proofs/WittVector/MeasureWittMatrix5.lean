import Proofs.WittVector.WittMatrixDet18
import Proofs.WittVector.WittMatrixLinearMap3
import Proofs.WittVector.WittMatrixDetLe2

section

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

def wittZmodNnrealDef_2 (ξ : matrixZmodNnrealDef_2 W n) (V : Bool → aux_sym_1797 → ZMod (p ^ n))
    (L : ZMod (p ^ n) → AuxNs5727 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (aux_sym_7932 p)ˣ) (y : AuxNs265 p) (a : Unit × Fin n → ℝ≥0),
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((L z).tor p D (auxDef_10369 D t)) • ξ V (matrixDef_132 y) a)
      (ξ V (matrixDef_132 ((z.val : AuxNs265 p) + WittVector.teichmuller p ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) *
          (y - (z.val : AuxNs265 p)))) a)

def wittZmodNnrealDef (ξ : matrixZmodNnrealDef_2 W n) (V : Bool → aux_sym_1797 → ZMod (p ^ n))
    (L : ZMod (p ^ n) → AuxNs5727 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : aux_sym_7932 p) (y : AuxNs265 p) (a : Unit × Fin n → ℝ≥0),
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (zmodDef_163 L D w (auxDef_13542 D t)) • ξ V (matrixDef_132 y) a)
      (ξ V (matrixDef_132 (y + WittVector.teichmuller p t * (w.val : AuxNs265 p))) a)

def wittEventuallyFilterDef {D : AuxNs413 W} (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : aux_sym_3844.{0} (aux_sym_7932 p))
      (X : AuxNs2134 o Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)))
    (φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26) (hφ : aux_sym_3844.AuxNs2400 φ), auxDef_1628 S U lam o ξ →
    (∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) → ∀ z : AuxNs265 p, ∃ c : ℝ,
        ∀ᶠ D in atTop,
      ∀ x : AuxNs265 p, (WittVector.frobenius)^[D + o] x = z →
        aux_sym_7087 (auxDef_4375 (aux_decl_711 (fun y => (X.aux_sym_3472 y).map hφ) D x) • ((X.aux_sym_3472 0).map hφ).up)
          (ξ (zmodDef_166 (aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o)) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p o)) 0) (matrixDef_132 z)
              (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs3101 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)),
      auxDef_1628 S U lam m ξ →
    auxDef_1628 S U lam o aux_sym_444 → ∀ {A : Type} [Fintype A] [DecidableEq A]
        (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (AuxNs265 p)), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
      (∀ k, ∃ r : ℤ, (p : AuxNs265 p) ^ (o + 1) ∣ w () k - r) →
      aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def zmodEventuallyFilterDef : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (aux_sym_7932 p)ˣ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1)))
      (N N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      aux_sym_7087 (auxDef_4375 (N'.tor p D (auxDef_10369 D t⁻¹)) •
          S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω =>
              aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))
        (auxDef_4375 (N.tor p D (auxDef_10369 D t)) •
          S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω =>
              aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))
        (C / (p : ℝ) ^ D)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_3669 {A : Type} (r : A → AuxNs265 p) : Matrix Unit A (AuxNs265 p) := Matrix.of fun _ => r

def wittSumDef {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → aux_sym_7932 p) : A →
    AuxNs265 p :=
  ∑ l, Pi.single (k l) ((p : AuxNs265 p) ^ c l * WittVector.teichmuller p (t l))

def wittZmodFinsetDef_2 (ξ : matrixZmodNnrealDef_2 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A]
    [DecidableEq L]
    [DecidableEq N] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (V : N × L → aux_sym_1797 → ZMod (p ^ n)) (k : L → A)
        (c : L → ℕ)
    (t : L → aux_sym_7932 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (aux_sym_3669 (Sum.elim 0 fun q => if q.1 = i then 1 else 0))
      (Pi.single ((), j) 1) ⊞₂
    aux_sym_1256.aux_sym_4518 Finset.univ fun l => ξ (Sum.elim Z V)
      (aux_sym_3669 (Sum.elim (Pi.single (k l) ((p : AuxNs265 p) ^ c l * WittVector.teichmuller p (t l)))
          (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def AuxNs3574 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
      (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
        (N L : ℕ)
      (V : Fin (N + 1) × Fin L → aux_sym_1797 → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ)
      (t : Fin L → aux_sym_7932 p) (j : Fin n),
      AuxNs2909 (fun ω α => Sum.elim Z V α ω) → AuxNs564 (aux_sym_3669 (wittSumDef k c t)) →
      dist (ξ Z (aux_sym_3669 (wittSumDef k c t)) (Pi.single ((), j) 1))
          (aux_sym_1256.aux_sym_4518 Finset.univ fun i =>
              ((N + 1 : ℕ) : ℝ≥0)⁻¹ • wittZmodFinsetDef_2 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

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
    (∃ N : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ
        (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) true N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) ∧ N.aux_sym_9054 =
          S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1)) ∧
    ∃ N' : AuxNs5727 W.M, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (o + 1)) aux_sym_444
        (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω)) false N' ∧
      N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) ∧ N'.aux_sym_9054 =
          S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0)

def AuxNs2604 : Prop := matrixZmodPrimeDef_2 → AuxNs2258 → zmodFinsetDef_20

def wittZmodFinsetDef : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : matrixZmodNnrealDef_2 W (m + 1)) (aux_sym_444 : matrixZmodNnrealDef_2 W (o + 1)) (ι : ℕ ↪ ℕ)
    (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1))) (c : ℕ) (t : aux_sym_7932 p), auxDef_1628 S U lam m ξ →
             auxDef_1628 S U lam o aux_sym_444 →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    (∃ I : Finset aux_sym_247, aux_sym_6593 p m ι 1 ∉ I ∧ DependsOn aux_sym_10208 (I : Set aux_sym_247)) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    aux_sym_444 (fun b ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω))
             (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0)
          (matrixDef_132 ((p : AuxNs265 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def auxDef_9787 : Prop := AuxNs3848 → AuxNs3101 → zmodFinsetDef_20 → zmodEventuallyFilterDef →
    wittZmodFinsetDef

def AuxNs6569 : Prop := wittZmodFinsetDef → primeNnrealDef_2 fun S U lam m =>
    matrixZmodDef_29 S U lam m aux_decl_654

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def AuxNs1880 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : AuxNs5727 W.M),
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    aux_sym_6440.AuxNs3561 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.aux_sym_9054 else N'.aux_sym_9054)

def zmodDef_115 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1)))
      (N N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m)) → N.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) 1) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    aux_sym_6440.AuxNs5301 (N'.up ⊞₂ N.up) (N'.aux_sym_9054 ⊞₂ N.aux_sym_9054)
      (S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω =>
          aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))

def AuxNs2709 : Prop := primeNnrealDef_2 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (aux_sym_10208 : aux_sym_1797 → ZMod (p ^ (m + 1)))
      (N' : AuxNs5727 W.M), c ≤ o →
    (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) →
    AuxNs2909 (fun ω b => zmodDef_166 aux_sym_10208 (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 b ω) →
    N'.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 0 : aux_sym_7019 p o)) → N'.aux_sym_9054 =
        S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.aux_sym_122 p D c'
      (S.G (aux_sym_9676 U) (o + 1) (o + 1) (fun ω =>
          aux_sym_1256.aux_sym_27 p (o + 1) (aux_sym_10208 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) ω)))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

namespace AuxNs6226
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_lem_20222 {p D : ℕ} (hp : p ≠ 0) {N₁ N₂ : AuxNs5727 M}
    (hC : aux_sym_6440.AuxNs3561 (fun b : Bool => if b then N₂.up else N₁.up)
        (fun b => if b then N₂.aux_sym_9054 else N₁.aux_sym_9054))
    {y : M.F} (hk : aux_sym_6440.AuxNs5301 (N₁.up ⊞₂ N₂.up) (N₁.aux_sym_9054 ⊞₂ N₂.aux_sym_9054) y) {c : ℝ} (hF : N₁.aux_sym_122 p D c y)
    (t : Kˣ) :
    aux_sym_7087 (auxDef_4375 (N₁.tor p D t⁻¹) • y) (auxDef_4375 (N₂.tor p D t) • y) ((c + c) / (p : ℝ) ^ D) := by
  obtain ⟨C, coord, -⟩ := hC.aux_lem_32137
  have H₁ : AuxNs3779 C fun q => q false :=
    ⟨measurable_pi_apply _, AuxNs6650.of_measurable_lem_8 C (measurable_pi_apply _) fun a =>
        (coord false a).1⟩
  have H₂ : AuxNs3779 C fun q => q true :=
    ⟨measurable_pi_apply _, AuxNs6650.of_measurable_lem_8 C (measurable_pi_apply _) fun a =>
        (coord true a).1⟩
  have e₁ : auxDef_1654 H₁ = N₁ := aux_eq_lem_10715 H₁ (fun a => (coord false a).1) fun a => (coord false a).2
  have e₂ : auxDef_1654 H₂ = N₂ := aux_eq_lem_10715 H₂ (fun a => (coord true a).1) fun a => (coord true a).2
  have eL : (H₁.add H₂).mem.toLp (fun q => q false + q true) = H₁.mem.toLp _ + H₂.mem.toLp _ :=
    H₁.mem.toLp_add H₂.mem
  have up : (auxDef_1654 (H₁.add H₂)).up = N₁.up ⊞₂ N₂.up := by
    rw [← e₁, ← e₂]
    show C.aux_sym_5807 _ = C.aux_sym_5807 _ ⊞₂ C.aux_sym_5807 _
    rw [← C.aux_lem_8687]
    exact congrArg C.aux_sym_5807 eL
  have aux_sym_9054 : (auxDef_1654 (H₁.add H₂)).aux_sym_9054 = N₁.aux_sym_9054 ⊞₂ N₂.aux_sym_9054 := by
    rw [← e₁, ← e₂]
    show C.aux_sym_5807 _ = C.aux_sym_5807 _ ⊞₂ C.aux_sym_5807 _
    rw [← C.aux_lem_8687, ← neg_add]
    exact congrArg (fun f => C.aux_sym_5807 (-f)) eL
  have aux_sym_10934 : (auxDef_1654 (H₁.add H₂)).AuxNs5301 y := by
    show aux_sym_6440.AuxNs5301 _ _ y
    rw [up, aux_sym_9054]
    exact hk
  have F₀ : (auxDef_1654 (H₁.add H₂)).aux_sym_122 p D 0 y := AuxNs5727.aux_sym_122.aux_lem_19617 aux_sym_10934
  have F₁ : (auxDef_1654 H₁).aux_sym_122 p D c y := e₁ ▸ hF
  have F₂ : (auxDef_1654 H₂).aux_sym_122 p D c y := by
    intro f hf hper
    have back : ∀ a, f (a - 1 / (p : ℝ) ^ D) = f a := fun a => by
      rw [← hper (a - 1 / (p : ℝ) ^ D), sub_add_cancel]
    have sh := aux_lem_26892 H₁ (H₁.add H₂) F₁ F₀ (φ := fun q : ℝ × ℝ => f (q.2 - q.1))
      (hf.comp (measurable_snd.sub measurable_fst))
      (fun b a => by simp only; rw [sub_add_eq_sub_sub, back])
      (fun a b => by simp only; rw [add_sub_right_comm, hper])
    rw [add_zero] at sh
    rw [aux_eq_lem_11322 H₂ hf]
    convert sh using 2
    funext q
    simp
  have fix : auxDef_4375 ((auxDef_1654 (H₁.add H₂)).tor p D t) • y = y :=
    aux_eq_lem_16080 fun a => by rw [AuxNs5727.aux_eq_lem_13575]; exact AuxNs5727.aux_lem_17870 (aux_sym_10934 a) _
  have aux_sym_3679 := aux_lem_31851 H₁ H₂ hp F₁ F₂ t
  rw [fix, e₁, e₂, map_mul, mul_smul] at aux_sym_3679
  have := aux_sym_3679.symm.smul (auxDef_4375 (N₁.tor p D t))⁻¹
  rw [inv_smul_smul, ← map_inv, ← map_inv] at this
  exact this.symm

end AuxNs6226
end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058

theorem aux_lem_11499 (comm : AuxNs1880) (aux_sym_10934 : zmodDef_115) (aux_sym_3124 : AuxNs2709) :
    zmodEventuallyFilterDef := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c t aux_sym_10208 N N' hc h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  obtain ⟨c', hc'⟩ := aux_sym_3124 p W Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N' hc h_step_23599 hunif h_step_24539 h_step_29155
  have hC := comm p W Dg S U lam m hU hI ok o ho ι N N' h_step_3933 h_step_3918 h_step_24539 h_step_29155
  have hk := aux_sym_10934 p W Dg S U lam m hU hI ok o ho ι c aux_sym_10208 N N' hc h_step_23599 hunif h_step_3933 h_step_3918 h_step_24539 h_step_29155
  refine ⟨c' + c', hc'.mono fun D hD => ?_⟩
  have e : auxDef_10369 D t⁻¹ = (auxDef_10369 D t)⁻¹ := by simp [auxDef_10369]
  rw [e]
  exact AuxNs6226.aux_lem_20222 (Fact.out : p.Prime).ne_zero hC hk hD (auxDef_10369 D t)

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058

theorem aux_lem_32052 (aux_sym_6674 : AuxNs3101) (levels : AuxNs2604)
    (comm : AuxNs1880)
    (aux_sym_10934 : zmodDef_115) (aux_sym_3124 : AuxNs2709) (aux_sym_10276 : auxDef_9787)
    (standard : AuxNs6569)
    (move : matrixZmodPrimeDef_2) (aux_sym_948 : AuxNs2258) : auxDef_8543 :=
  fun lim => standard (aux_sym_10276 lim aux_sym_6674 (levels move aux_sym_948) (aux_lem_11499 comm aux_sym_10934 aux_sym_3124))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end
