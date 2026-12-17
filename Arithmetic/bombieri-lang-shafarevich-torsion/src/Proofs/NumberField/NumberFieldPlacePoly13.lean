import Proofs.Polynomial.Poly
import Proofs.NumberField.NumberFieldPlacePoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604
open Polynomial NumberField Height Module
open Polynomial.Bivariate (swap)

abbrev aux_sym_4014 : Type := AlgebraicClosure ℚ

section AuxNs6255
variable {L : Type} [Field L]

def ev (G : L[X][X]) (z : L × L) : L := evalEval z.1 z.2 G

def polySubmoduleDef (L : Type) [Field L] (p q : ℕ) : Submodule L (L × L → L) :=
  Submodule.span L (ev '' (box p q : Set L[X][X]))

def aux_sym_332 {aux_sym_3628 : Type} (V : Submodule L (aux_sym_3628 → L)) (Z : Finset aux_sym_3628) : ℕ :=
  finrank L (V.map (LinearMap.funLeft L L (Subtype.val : Z → aux_sym_3628)))

def aux_sym_347 (G : L[X][X]) (x : L) : L[X] := G.map (evalRingHom x)

open Classical in
def aux_sym_8060 (G : L[X][X]) (x : L) : Finset L := (aux_sym_347 G x).roots.toFinset

def AuxNs57 (O₁ O₂ : L[X][X]) (x x' : L) : Prop := ∃ y ∈ aux_sym_8060 O₁ x, x' ∈ aux_sym_8060 (swap O₂) y

def aux_sym_142 (O₁ O₂ : L[X][X]) (x : L) : Prop :=
  (aux_sym_8060 O₁ x).card = polyDef_208 O₁ ∧ ∀ y ∈ aux_sym_8060 O₁ x, (aux_sym_8060 (swap O₂) y).card = aux_decl_550 O₂

def aux_sym_4184 (O₁ O₂ : L[X][X]) (x : L) : L :=
  ((polyDef_208 O₁ * aux_decl_550 O₂ : ℕ) : L) * x - ∑ y ∈ aux_sym_8060 O₁ x, ∑ x' ∈ aux_sym_8060 (swap O₂) y, x'

def aux_decl_607 (G : L[X][X]) (n : ℕ) : L → Prop :=
  Nat.rec (motive := fun _ => L → Prop) (fun _ => True)
    (fun _ ih v => (aux_sym_347 G v).Splits ∧ (aux_sym_347 (swap G) v).Splits ∧ (∀ r ∈ aux_sym_8060 G v, ih r) ∧ ∀ r ∈ aux_sym_8060 (swap G) v, ih r) n

theorem of_poly_lem_230 (G : L[X][X]) (v : L) : aux_decl_607 G 0 v := trivial

theorem iff_of_poly_lem_7 (G : L[X][X]) (n : ℕ) (v : L) : aux_decl_607 G (n + 1) v ↔ (aux_sym_347 G v).Splits ∧ (aux_sym_347 (swap G) v).Splits ∧
    (∀ r ∈ aux_sym_8060 G v, aux_decl_607 G n r) ∧ ∀ r ∈ aux_sym_8060 (swap G) v, aux_decl_607 G n r := Iff.rfl

def aux_sym_3781 {r : ℕ} (v : AbsoluteValue L ℝ) (M : Matrix (Fin r) (Fin r) L) : ℝ :=
  ∑ i, Real.log (⨆ l, v (M i l)) - Real.log (v M.det)

end AuxNs6255

section AuxNs2209
variable {K L : Type} [Field K] [Field L] [NumberField L]

structure aux_sym_5838 (s s' : K →+* L) (p₀ : ℕ) where
  S : Finset (FinitePlace L)
  p : FinitePlace L → ℕ
  prime : ∀ w ∈ S, (p w).Prime
  aux_sym_7269 : ∀ w ∈ S, p₀ < p w
  small : ∀ w ∈ S, w ((p w : ℕ) : L) < 1
  law : ∀ w ∈ S, ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

variable {s s' : K →+* L} {p₀ : ℕ}

def aux_sym_5838.aux_sym_73 (Λ : aux_sym_5838 s s' p₀) (w : FinitePlace L) : ℝ := -Real.log (w ((Λ.p w : ℕ) : L))

def aux_sym_5838.wt (Λ : aux_sym_5838 s s' p₀) : ℝ := ∑ w ∈ Λ.S, Λ.aux_sym_73 w

def aux_sym_5838.aux_sym_330 (Λ : aux_sym_5838 s s' p₀) (D : ℕ) (c c' : FinitePlace L → L) : ℝ :=
  ∑ w ∈ Λ.S, aux_sym_2567 D w (Λ.p w) ![c w, 1] ![c' w, 1]

structure AuxNs2911 (K L : Type) [Field K] [Field L] [NumberField L] where
  a : FinitePlace L → K
  c : FinitePlace L → K
  ne : ∀ w, c w ≠ 0

def AuxNs2911.u (τ : AuxNs2911 K L) (s : K →+* L) (x : L) : FinitePlace L → L := fun w => (x - s (τ.a w)) / s (τ.c w)

def AuxNs5263 (σ σ' : K →+* aux_sym_4014) (p₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ Y : Finset aux_sym_4014, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* aux_sym_4014) (s s' : K →+* L),
    j.comp s = σ ∧ j.comp s' = σ' ∧ (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : aux_sym_5838 s s' p₀, θ * finrank ℚ L ≤ Λ.wt

def AuxNs5479 (U : ℝ) (n : ℕ) (A : Set L) : Prop :=
  ∃ g : Fin (n ^ 2) → L[X], Submodule.span L (Set.range g) = degreeLT L (n ^ 2) ∧
    ∀ x ∈ A, logHeight (fun a => (g a).eval x) ≤ 2 * n * U

end AuxNs2209

structure aux_sym_5591 where
  (D Q s₀ m j₀ M M' T s₁ j₁ E N p₀ : ℕ)
  hD : 1 ≤ D
  hQ : 1 ≤ Q
  hm : s₀ ^ 2 = m + 1
  aux_sym_1236 : 3 ≤ m
  aux_sym_1391 : 8 * j₀ * D ≤ m + 1
  aux_sym_2290 : 64 * Q * s₀ < j₀
  hM : 6 * (m + 1) + 1 ≤ M
  hM' : 5760 * m ^ 2 * Q * D ≤ M'
  hT : 3456 * M' * m ^ 4 ≤ T
  hj₁ : 4 * T * j₁ * D ≤ s₁ ^ 2
  fld_306 : 32 * T * Q * s₁ < j₁
  hs₁ : 2 * (m + 1) ≤ s₁
  hE : 60 * m ^ 3 * (44 * m ^ 4 * M ^ 2) * s₁ ≤ E
  hN : 4096 * m ^ 2 * M' * (3 * m ^ 2 * (16 * m ^ 4 * M * E + 8 * m ^ 2 * s₁ ^ 2 + 8 * m ^ 3)) ≤ N
  hp : 4 * m * s₁ ^ 2 + 2 ≤ p₀

namespace aux_sym_5591
variable (P : aux_sym_5591)
def aux_sym_10526 : ℕ := 44 * P.m ^ 4 * P.M ^ 2
def aux_sym_4386 : ℕ := 16 * P.m ^ 4 * P.M * P.E + 8 * P.m ^ 2 * P.s₁ ^ 2 + 8 * P.m ^ 3
def fail : ℕ := 3 * P.m ^ 2 * P.aux_sym_4386
def aux_sym_255 : ℝ := P.M / (P.M - 1)
end aux_sym_5591

section Setup
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

structure AuxNs421 (L : Type) [Field L] [NumberField L] (P : aux_sym_5591) (U : ℝ) where
  hh : L → ℝ
  nonneg : ∀ x, 0 ≤ hh x
  close : ∀ x, |hh x - logHeight₁ x| ≤ U
  B₀ : L[X]
  B₁ : L[X]
  aux_sym_2076 : B₀.natDegree ≤ P.E
  aux_sym_3360 : B₁.natDegree ≤ P.E
  aux_sym_2855 : B₁ ≠ 0
  aux_sym_1576 : ∀ c : L, B₀ - C c * B₁ ≠ 0
  mul : ∀ x, B₁.eval x ≠ 0 → hh (B₀.eval x / B₁.eval x) = P.E * hh x
  fld_1984 : AuxNs5479 U P.s₀ {x | P.s₀ * hh x ≤ U}
  fld_242 : AuxNs5479 U P.s₁ {x | P.s₁ * hh x ≤ U}

def AuxNs421.AuxNs1035 {P : aux_sym_5591} {U : ℝ} (A : AuxNs421 L P U) (s : K →+* L) (X : Finset K) (t : K → K) : Prop :=
  ∀ x ∈ X, A.B₁.eval (s x) ≠ 0 ∧ s (t x) = A.B₀.eval (s x) / A.B₁.eval (s x) ∧ P.E * P.s₀ * A.hh (s x) ≤ U

structure AuxStruct10 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] where
  P : aux_sym_5591
  U : ℝ
  s : K →+* L
  s' : K →+* L
  Λ : aux_sym_5838 s s' P.p₀
  A : AuxNs421 L P U
  A' : AuxNs421 L P U
  X : Finset K
  t : K → K
  hD : finrank ℚ K ^ 2 ≤ P.D
  hU : (finrank ℚ L : ℝ) ≤ U
  hwt : U ≤ P.Q * Λ.wt
  hX : P.m + 1 ≤ X.card
  aux_sym_1605 : A.AuxNs1035 s X t
  fits' : A'.AuxNs1035 s' X t

namespace AuxStruct10
variable (S : AuxStruct10 K L)

def aux_sym_92 (x : K) : L × L := (S.s x, S.s' x)

def aux_sym_246 (τ : AuxNs2911 K L) (z : L × L) : ℝ := S.Λ.aux_sym_330 S.P.D (τ.u S.s z.1) (τ.u S.s' z.2)

def auxDef_4316 (τ : AuxNs2911 K L) (x x' : L) : ℝ := S.Λ.aux_sym_330 S.P.D (τ.u S.s x) (τ.u S.s x')

open Classical in
def on (G : L[X][X]) : Finset K := S.X.filter fun x => ev G (S.aux_sym_92 x) = 0

open Classical in
def auxDef_1821 (τ : AuxNs2911 K L) (A : Finset K) : Prop :=
  A ⊆ S.X ∧ A.card = S.P.m + 1 ∧
    ∀ w ∈ S.Λ.S, ∀ c : L, 2 * (A.filter fun a => aux_sym_78 w ![τ.u S.s (S.s a) w, 1] ![c, 1] < 1).card ≤ A.card

def aux_decl_768 (τ : AuxNs2911 K L) : Prop :=
  ∀ (c : FinitePlace L → L) (T : Finset L),
    (∀ x ∈ T, S.P.s₀ * S.A.hh x ≤ S.U ∧ 8 * S.Λ.aux_sym_330 S.P.D (τ.u S.s x) c ≤ S.Λ.wt) → T.card ≤ S.P.m

def auxDef_2247 (aux_sym_4578 : L[X][X]) : Prop :=
  aux_sym_4578 ≠ 0 ∧ aux_sym_4578 ∈ box S.P.m S.P.m ∧ ∀ x ∈ S.X, ev aux_sym_4578 (S.aux_sym_92 x) = 0 ∧ ev aux_sym_4578 (S.aux_sym_92 (S.t x)) = 0

def AuxNs392 (aux_sym_4578 : L[X][X]) : Prop :=
  S.auxDef_2247 aux_sym_4578 ∧ ∀ x ∈ S.X, aux_decl_607 aux_sym_4578 (2 * S.P.m + 2) (S.s x) ∧ aux_decl_607 aux_sym_4578 (2 * S.P.m + 2) (S.s' x)

def auxDef_4857 (aux_sym_4578 aux_sym_1797 : L[X][X]) : Prop := AuxNs699 S.P.m aux_sym_1797 ∧ aux_sym_1797 ∣ aux_sym_4578 ∧ S.P.N < (S.on aux_sym_1797).card

def aux_sym_5586 (ρ : ℝ) (z : L × L) : Prop :=
  S.P.E * S.A'.hh z.2 ≤ ρ * S.P.aux_sym_255 * (S.P.E * S.A.hh z.1) + 2 * S.P.aux_sym_10526 * S.U ∧
    S.P.E * S.A.hh z.1 ≤ ρ⁻¹ * S.P.aux_sym_255 * (S.P.E * S.A'.hh z.2) + 2 * S.P.aux_sym_10526 * S.U

def auxDef_5211 (aux_sym_1797 : L[X][X]) (ρ : ℝ) : Prop :=
  1 ≤ S.P.m * ρ ∧ ρ ≤ S.P.m ∧ ∃ aux_sym_2678 : Finset (L × L), aux_sym_2678.card ≤ 8 * S.P.m ^ 4 * S.P.M * S.P.E ∧
    ∀ z, ev aux_sym_1797 z = 0 → z ∉ aux_sym_2678 → S.aux_sym_5586 ρ z

def AuxNs2000 (aux_sym_4578 O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) : Prop :=
  S.AuxNs392 aux_sym_4578 ∧ S.auxDef_4857 aux_sym_4578 O₁ ∧ S.auxDef_4857 aux_sym_4578 O₂ ∧ S.auxDef_5211 O₁ ρ₁ ∧ S.auxDef_5211 O₂ ρ₂ ∧ ρ₁ ≤ ρ₂ ∧
    aux_decl_550 O₁ * polyDef_208 O₂ ≤ polyDef_208 O₁ * aux_decl_550 O₂ ∧ ¬ (aux_decl_550 O₂ = 1 ∧ Associated O₁ O₂)

def auxDef_8452 (τ₁ τ₂ : AuxNs2911 K L) (ρ : ℝ) (z : L × L) : Prop :=
  S.aux_sym_5586 ρ z ∧ (S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U →
    S.P.T * S.aux_sym_246 τ₁ z ≤ S.Λ.wt ∧ S.P.T * S.aux_sym_246 τ₂ z ≤ S.Λ.wt)

def aux_sym_107 (O₁ O₂ : L[X][X]) (τ : AuxNs2911 K L) (x : L) (aux_sym_995 : Finset L) : Prop :=
  (∀ v, v ∈ aux_sym_995 ↔ Relation.ReflTransGen (AuxNs57 O₁ O₂) x v) ∧ aux_sym_995.card ≤ S.P.m ∧
    ∀ v ∈ aux_sym_995, aux_sym_142 O₁ O₂ v ∧ (∃ v', AuxNs57 O₁ O₂ v v' ∧ v' ≠ v) ∧ S.P.T * S.auxDef_4316 τ x v ≤ 2 * S.P.m * S.Λ.wt

end AuxStruct10
end Setup
end AuxNs604
