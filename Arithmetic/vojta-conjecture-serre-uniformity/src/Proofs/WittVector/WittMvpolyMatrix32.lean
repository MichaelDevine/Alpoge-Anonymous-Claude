import Proofs.General.AuxLemmas652
import Proofs.WittVector.WittNumberFieldMatrix3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.E.aux_sym_5792
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def auxDef_100 (D : ℕ) (x : aux_sym_384 dep → AuxNs265 p) (y : ι → AuxNs265 p) : Prop :=
  ∀ β : aux_sym_384 dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def mvpolyLinearMapFinsetDef_4 (π : ∀ N : ℝ, AuxStruct4 (aux_sym_7932 p) dep →ₗ[aux_sym_7932 p] aux_sym_5392 p dep (aux_sym_7932 p) N) (e : AuxStruct4 (aux_sym_7932 p) dep) (y : ι → AuxNs265 p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((submoduleDef_87 p dep (aux_sym_7932 p) (aux_sym_5845 T) θ).map (LinearMap.mulLeft (aux_sym_7932 p) e)).map (π N) =
      aux_decl_558 p dep (aux_sym_7932 p) N (submoduleComapDef dep (aux_sym_7932 p) y (aux_sym_5845 T) θ)

def aux_decl_827 {A : Type} [Ring A] [Algebra (aux_sym_7932 p) A] (D : ℕ) (t : aux_sym_87 (aux_sym_9450.auxDef_1572 dep) →₀ A)
    (ϱ : AuxStruct4 (aux_sym_7932 p) dep →ₐ[aux_sym_7932 p] A) (e : AuxStruct4 (aux_sym_7932 p) dep) (x : aux_sym_384 dep → AuxNs265 p) : Prop :=
  ∃ J ∈ aux_sym_2433 p (aux_sym_7932 p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ aux_sym_2433 p (aux_sym_7932 p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def primeDef_39 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → AuxNs265 p) → AuxStruct4 (aux_sym_7932 p) dep, AuxNs172 p dep (aux_sym_7932 p) π e ∧ (∀ y, mvpolyLinearMapFinsetDef_4 π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (aux_sym_7932 p) A] (D : ℕ) (t : aux_sym_87 (aux_sym_9450.auxDef_1572 dep) →₀ A), AuxNs5071 p (aux_sym_7932 p) t →
      (∀ I (β : aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) →
      ∃ ϱ ν, Lift p (aux_sym_7932 p) D t e ϱ ν ∧ ∀ x y, auxDef_100 D x y → aux_decl_827 D t ϱ (χ y) x

def AuxNs3243 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : aux_sym_3844.{0} (aux_sym_7932 p)) (κ : ℝ) (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591), P.AuxNs149 j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : AuxNs4275 X D c,
    ∃ m : AuxNs462 X P D, ∀ (x : B → AuxNs265 p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (aux_sym_4076 T) 0 a).linearMapDef_4 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxNs5507.aux_sym_8177 p j D d β) → (m.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 m.a.T x) ≤ m.lift (Y a)

section PrimeDistCardStruct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AuxNs2746 dep)
structure FinsetSumStruct4 (y : ι → AuxNs265 S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, aux_sym_3844.aux_sym_6360 (S.X.M S.P ⊓ Y a ⊔ S.X.AuxStruct4 S.P) = aux_sym_3844.aux_sym_6360 (S.X.M S.P ⊓ S.X.Y 0 (aux_sym_4076 (aux_sym_325 dep T)) 0 a ⊔ S.X.AuxStruct4 S.P)
  move : ∃ (x : aux_sym_384 dep → AuxNs265 S.p) (e : AuxStruct4 (aux_sym_7932 S.p) dep), mvpolyLinearMapFinsetDef_4 S.h.π e y ∧ aux_decl_827 S.aux_sym_4684 S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ aux_sym_325 dep T, (S.P.A + S.P.Δ - 3 - AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β) →
      (S.m.a.G.aux_sym_60 {d}).linearMapDef_4 (aux_sym_2167 S.m.a.T x) ≤ S.m.lift (Y a)
def aux_decl_732 (Z : S.Ω.Sub Unit) (b : Submodule (aux_sym_7932 S.p) (aux_sym_5392 S.p dep (aux_sym_7932 S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (aux_sym_325 dep T).Nonempty ∧ FinsetSumStruct4 S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P ∧
    b = aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N (submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_5845 T) θ)) ∨ S.Pair Z b
end PrimeDistCardStruct

def cardDef_111 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  auxDef_9887 dep (auxDef_324 (aux_sym_5 dep) C₀) 1 fun S C => ∀ t, S.AuxStruct27 t C₀ → ∀ y T Y θ, (aux_sym_325 dep T).Nonempty → FinsetSumStruct4 S y T Y →
    AuxStruct315.aux_decl_247 (S.aux_sym_7112 t (S.X.M S.P ⊓ Y ((aux_sym_325 dep T).card * S.P.A - θ) ⊔ S.X.AuxStruct4 S.P))
      (S.aux_decl_364 t (aux_decl_558 S.p dep (aux_sym_7932 S.p) S.P.N (submoduleComapDef dep (aux_sym_7932 S.p) y (aux_sym_5845 T) θ))) ≤ C * S.P.ε * S.X.aux_sym_7933 S.P

def AuxNs1141 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  auxDef_9887 dep (aux_sym_10846 (aux_sym_5 dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : aux_sym_7815 α),
    (x.AuxNs366 fun a => aux_decl_732 S (Z a) (b a)) → (y.AuxNs366 fun a => aux_decl_732 S (Z a) (b a)) →
    |AuxStruct315.rel (x.eval Z) (y.eval Z) - S.X.aux_sym_7933 S.P * (finrankSubmoduleDef_10 (x.eval b) (y.eval b) /
      Module.finrank (aux_sym_7932 S.p) (aux_sym_5392 S.p dep (aux_sym_7932 S.p) S.P.N))| ≤ C * (aux_decl_877 x + aux_decl_877 y) * S.P.ε * S.X.aux_sym_7933 S.P

def matrixZmodPrimeDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : G.AuxStruct196 dep → A → AuxNs265 p) (Z' : A' → aux_sym_1797 → ZMod (p ^ n))
  (w' : G.AuxStruct196 dep → A' → AuxNs265 p) (x : aux_sym_7815 (G.AuxNs470 dep (ι → AuxNs265 p))), AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => Z α ω) →
    AuxNs564 (Matrix.of w) → AuxNs2909 (fun ω α => Z' α ω) → AuxNs564 (Matrix.of w') →
    AuxStruct315.val (x.eval (auxDef_2123 ξ Z w σ)) = AuxStruct315.val (x.eval (auxDef_2123 ξ Z' w' σ))

def wittZmodPrimeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n))
  (s : Finset (ι → AuxNs265 p)), p ≠ 2 → (∀ i, dep i ≤ n) → AuxNs4129 ζ ξ κ l → AuxNs2909 (fun ω α => E α ω) →
    ∃ (d : AuxStruct249 ζ κ (aux_sym_10603 dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : AuxNs4275 d.aux_sym_3431 D c, ∀ y ∈ s, ∀ x, auxDef_100 D x y →
      ∀ (T : Finset (aux_sym_384 dep)) (a : ℝ), (d.aux_sym_3431.Y 0 (aux_sym_4076 T) 0 a).linearMapDef_4 (u.U x).1 ≤
        auxDef_2123 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), aux_sym_4076 T, 0, a - c / (p : ℝ) ^ D⟩

def auxDef_1438 : Prop := auxDef_13981 → cardDef_120 → cardDef_19 → cardDef_111
def auxDef_7865 : Prop := auxDef_4928 → cardDef_111 → auxDef_4553 → nnrealDef_153 → auxDef_13981 → cardDef_122 → AuxNs1141
def auxDef_5078 : Prop := primeDef_39 → AuxNs3243 → matrixZmodPrimeDef_10 → wittZmodPrimeDef_5 → AuxNs1141 →
  wittMatrixZmodDef_2 aux_decl_896

end aux_sym_5167.aux_sym_10058
