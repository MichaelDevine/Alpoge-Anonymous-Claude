module
public import Proofs.Polynomial.PolyCoeffSum
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

structure AuxNs38 : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [h_step_37514 : Fintype Γ]
  base : Fin 2 → Γ
  aux_sym_4509 : Type
  [h_step_36964 : Fintype aux_sym_4509]
  wt : aux_sym_4509 → ℕ
  aux_sym_1698 : ∀ s, 0 < wt s
  s : Γ → Fin 3 → aux_sym_4509
  aux_sym_8720 : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → aux_sym_4509
  aux_sym_6531 : ∀ j, wt (inf j) = 40

attribute [instance] AuxNs38.h_step_37514 AuxNs38.h_step_36964

namespace AuxNs38

variable (σ : AuxNs38)

def auxDef_1669 : ℕ := 8 * σ.g - 8

abbrev aux_decl_918 : σ.Γ := σ.base 0

section AuxNs1229

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y])

def auxDef_9070 (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  aux_decl_932 d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def polyDef_147 (c : σ.Γ) : R[X][Y] :=
  σ.auxDef_9070 N c (σ.auxDef_1669 - 1) (derivative (G c))

def polyDef_168 (c : σ.Γ) : R[X][Y] :=
  aux_decl_533 (G σ.aux_decl_918) (N (σ.s c 0)) (N (σ.s c 1))

def AuxNs260 (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.aux_decl_918 ∣ u * (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 G N c ^ σ.auxDef_1669) ^ k -
    σ.auxDef_9070 N c (k * σ.auxDef_1669 ^ 2) u' *
      (σ.polyDef_168 G N c * derivative (G σ.aux_decl_918) ^ (σ.auxDef_1669 - 1)) ^ k

def auxDef_10965 : Prop :=
  G σ.aux_decl_918 ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.aux_decl_918 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.aux_decl_918 0) ^ 8 * derivative (G σ.aux_decl_918) ^ (4 * σ.auxDef_1669)))

end AuxNs1229

inductive AuxInd2 : Type
  | eqn (c : σ.Γ) (q : auxDef_43 σ.auxDef_1669)
  | num (c : σ.Γ) (s : σ.aux_sym_4509) (q : auxDef_43 (σ.wt s * σ.auxDef_1669 ^ 2))
  | unit (c : σ.Γ) (q : auxDef_43 (σ.auxDef_1669 + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : auxDef_43 (3 * σ.auxDef_1669 + 1))
  | irred (c : σ.Γ) (a : Fin (σ.auxDef_1669 + 1) × Fin (σ.auxDef_1669 - 1)) (q : auxDef_43 (4 * σ.auxDef_1669))
  | nonzero (c : σ.Γ) (q : auxDef_43 (4 * σ.auxDef_1669 ^ 3))

instance : Finite σ.AuxInd2 := by
  have : ∀ d, Finite (auxDef_43 d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.aux_sym_4509 := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.AuxInd2)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.AuxInd2 → R)

def aux_sym_4716 (c : σ.Γ) : R[X][Y] := aux_decl_641 fun q => x (.eqn c q)

def aux_sym_1845 (c : σ.Γ) (s : σ.aux_sym_4509) : R[X][Y] := aux_decl_762 fun q => x (.num c s q)

abbrev polyDef_198 (s : σ.aux_sym_4509) : R[X][Y] := aux_sym_1845 x σ.aux_decl_918 s

abbrev polyDef_45 : R[X][Y] := aux_sym_4716 x σ.aux_decl_918

def polyDef_17 (c : σ.Γ) : R[X][Y] := aux_decl_762 fun q => x (.unit c q)

def polyDef_74 (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := aux_decl_762 fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, AuxNs4957 (fun a q => x (.irred c a q)) fun a =>
    aux_decl_533 (aux_sym_4716 x c) (derivative (aux_sym_4716 x c)) (aux_decl_703 R σ.auxDef_1669 a) %ₘ aux_sym_4716 x c
  unit : ∀ c, aux_sym_4716 x c ∣
    aux_sym_1845 x c (σ.s c 0) * polyDef_17 x c - derivative (aux_sym_4716 x c) ^ (4 * σ.auxDef_1669 + 1)
  nonzero : ∀ c, AuxNs4957 (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (polyDef_198 x (σ.s c 0) * σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) c) %ₘ polyDef_45 x
  aux_sym_5966 : polyDef_45 x ∣ polyDef_198 x (σ.s σ.aux_decl_918 1) - C X * polyDef_198 x (σ.s σ.aux_decl_918 0)
  aux_sym_10859 : polyDef_45 x ∣ polyDef_198 x (σ.s σ.aux_decl_918 2) - Y * polyDef_198 x (σ.s σ.aux_decl_918 0)
  eqn : ∀ c, polyDef_45 x ∣ σ.auxDef_9070 (polyDef_198 x) c σ.auxDef_1669 (aux_sym_4716 x c)
  transition : ∀ c s, σ.AuxNs260 (aux_sym_4716 x) (polyDef_198 x) c (σ.wt s) (polyDef_198 x s) (aux_sym_1845 x c s)
  cover : ∀ b j, polyDef_45 x ∣ polyDef_198 x (σ.s (σ.base b) j) ^ (4 * σ.auxDef_1669 + 1) -
    ∑ b', σ.auxDef_9070 (polyDef_198 x) (σ.base b') (3 * σ.auxDef_1669 + 1) (polyDef_74 x b j b') *
      (polyDef_198 x (σ.s (σ.base b') 0) * σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) (σ.base b'))
  inf : σ.auxDef_10965 (aux_sym_4716 x) (polyDef_198 x)

def AuxNs348 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.aux_sym_4509) (L : α → auxDef_43 d → R) : Prop :=
  AuxNs4957 L fun a => polyDef_198 x (f a) %ₘ polyDef_45 x

end AuxNs38

structure AuxNs4401 (σ : AuxNs38) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.aux_sym_4509
  fld_2286 : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.auxDef_1669 * d) → σ.aux_sym_4509
  bot : Fin r → Fin (σ.auxDef_1669 * d) → σ.aux_sym_4509
  aux_sym_10379 : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  fld_1839 : Fin r → σ.aux_sym_4509
  fld_136 : ∀ i, σ.wt (fld_1839 i) = 4 * M
  fld_410 : Fin r → Fin (σ.auxDef_1669 * d) → σ.aux_sym_4509
  fld_21 : ∀ i e, σ.wt (fld_410 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace AuxNs4401

variable {σ : AuxNs38} (β : AuxNs4401 σ)

inductive CoeffInd : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.CoeffInd := Finite.of_equiv _ (proxy_equiv% β.CoeffInd)

variable {R : Type} [CommRing R]

structure AuxNs145 (G : R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.aux_decl_918 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.auxDef_1669)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  aux_sym_1393 : ∀ i, G ∣ N (σ.s σ.aux_decl_918 0) ^ β.M -
    (C (π - C (a i)) * N (β.fld_1839 i) + ∑ e, N (β.fld_410 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.CoeffInd → R)

def polyCoeffSumDef_2 : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def auxDef_7728 (i : Fin β.r) : R := y (.value i)

structure AuxNs364 (x : σ.AuxInd2 → R) : Prop where
  identities : β.AuxNs145 (AuxNs38.polyDef_45 x) (AuxNs38.polyDef_198 x) (polyCoeffSumDef_2 y) (auxDef_7728 y)
  inverse : ∀ i j, i ≠ j → (auxDef_7728 y i - auxDef_7728 y j) * y (.inverse i j) = 1

end AuxNs4401

end aux_sym_5167.aux_sym_3096
